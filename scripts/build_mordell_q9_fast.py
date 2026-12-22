#!/usr/bin/env python3
"""
RAM-adaptive, critical-path topological builder for project-11 Effective Mordell (Q^9)
and Rational abc (2,698 modules total).

Bypasses Lake's 13-worker swap thrashing and .c/.ilean/.setup.json overhead by
invoking Lean 4.34.1 directly (`lean -j 3 -R src <src> -o <olean>`) with adaptive
/proc/meminfo MemAvailable gating so all workers stay in pure RAM.
"""
import concurrent.futures
import heapq
import os
import pathlib
import re
import subprocess
import sys
import threading
import time

ROOT = pathlib.Path(os.environ.get("PROJECT11_ROOT", sys.argv[1] if len(sys.argv) > 1 else ".")).resolve()
SRC_DIR = ROOT / "src"
LIB_DIR = ROOT / ".lake" / "build" / "lib" / "lean"
LOG_FILE = ROOT / "build_fast.log"
LAKE_BIN = os.environ.get("LAKE_BIN") or str(pathlib.Path.home() / ".elan/bin/lake")
LEAN_BIN = os.environ.get("LEAN_BIN") or str(pathlib.Path.home() / ".elan/toolchains/leanprover--lean4---v4.34.1/bin/lean")

TARGET_ROOTS = [
    "Statements.MordellPlaneCurves",
    "Statements.MordellPlaneCurvesProved",
    "Statements.AbcInequalityRationals",
    "Statements.AbcInequalityRationalsProved",
]

EDITED_MILESTONES = [
    "P.M20073",
    "P.M29632",
    "P.M04019",
    "P.M44105",
    "P.M39455",
    "P.M24522",
    "P.M92723",
    "P.M58663",
    "P.M12451",
    "P.M35315",
    "P.M26061",
    "P.M10611",
    "P.M00823",
    "P.M09518",
    "Statements.MordellPlaneCurvesProved",
]

REPORT_MILESTONES = set(EDITED_MILESTONES) | set(TARGET_ROOTS)

IMP_RE = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)", re.M)
MOD_RE = re.compile(r"^\s*module\b", re.M)


def read_mem_status_mb() -> tuple[int, int]:
    """Return (MemAvailable_MB, SwapFree_MB) from /proc/meminfo."""
    mem_avail_kb = 4000 * 1024
    swap_free_kb = 1000 * 1024
    try:
        with open("/proc/meminfo", "r", encoding="utf-8") as fh:
            for line in fh:
                if line.startswith("MemAvailable:"):
                    mem_avail_kb = int(line.split()[1])
                elif line.startswith("SwapFree:"):
                    swap_free_kb = int(line.split()[1])
    except OSError:
        pass
    return mem_avail_kb // 1024, swap_free_kb // 1024


def get_lean_env() -> dict[str, str]:
    res = subprocess.run(
        [LAKE_BIN, f"--dir={ROOT}", "env", "printenv", "LEAN_PATH"],
        capture_output=True,
        text=True,
        check=True,
    )
    lean_path = res.stdout.strip()
    env = dict(os.environ)
    env["LEAN_PATH"] = lean_path
    return env


def mod_to_src(mod: str) -> pathlib.Path:
    return SRC_DIR / (mod.replace(".", "/") + ".lean")


def mod_to_olean(mod: str) -> pathlib.Path:
    return LIB_DIR / (mod.replace(".", "/") + ".olean")


def has_complete_artifacts(mod: str, is_mod: bool, src_mtime: float) -> bool:
    olean = mod_to_olean(mod)
    if not olean.exists():
        return False
    try:
        st = olean.stat()
        if st.st_size == 0 or st.st_mtime < src_mtime:
            return False
        if is_mod:
            base = str(olean)[:-6]  # strip '.olean'
            for ext in (".olean.server", ".olean.private", ".ir", ".ir.sig"):
                p = pathlib.Path(base + ext)
                if not p.exists() or p.stat().st_size == 0:
                    return False
        return True
    except OSError:
        return False


def main() -> int:
    t_start = time.time()
    LIB_DIR.mkdir(parents=True, exist_ok=True)
    log_fh = open(LOG_FILE, "w", encoding="utf-8")
    log_lock = threading.Lock()

    def log(msg: str) -> None:
        with log_lock:
            print(msg, flush=True)
            log_fh.write(msg + "\n")
            log_fh.flush()

    env = get_lean_env()

    # 1. Discover transitive local DAG from TARGET_ROOTS
    deps_of: dict[str, list[str]] = {}
    rev_deps: dict[str, list[str]] = {}
    is_module_map: dict[str, bool] = {}
    src_mtime_map: dict[str, float] = {}

    stack = list(TARGET_ROOTS)
    while stack:
        m = stack.pop()
        if m in deps_of:
            continue
        sf = mod_to_src(m)
        if not sf.exists():
            log(f"[FATAL] Missing source file for {m}: {sf}")
            return 1
        txt = sf.read_text(encoding="utf-8")
        is_module_map[m] = bool(MOD_RE.search(txt))
        src_mtime_map[m] = sf.stat().st_mtime
        local_deps = []
        seen_d = set()
        for d in IMP_RE.findall(txt):
            if d not in seen_d and mod_to_src(d).exists():
                seen_d.add(d)
                local_deps.append(d)
                if d not in deps_of:
                    stack.append(d)
        deps_of[m] = local_deps
        rev_deps.setdefault(m, [])
    for m, ds in deps_of.items():
        for d in ds:
            rev_deps.setdefault(d, []).append(m)

    # 2. Topological order (Kahn) to propagate rebuild necessity cleanly
    in_deg_full = {m: len(ds) for m, ds in deps_of.items()}
    q = [m for m, deg in in_deg_full.items() if deg == 0]
    topo_order = []
    while q:
        u = q.pop()
        topo_order.append(u)
        for v in rev_deps[u]:
            in_deg_full[v] -= 1
            if in_deg_full[v] == 0:
                q.append(v)

    if len(topo_order) != len(deps_of):
        log(f"[FATAL] Cycle detected in DAG: {len(topo_order)} vs {len(deps_of)}")
        return 1

    force_set: set[str] = set()
    needs_build: dict[str, bool] = {}
    max_dep_olean_mtime: dict[str, float] = {}

    for u in topo_order:
        dep_rebuilt = any(needs_build[d] for d in deps_of[u])
        dep_mtime = max((max_dep_olean_mtime[d] for d in deps_of[u]), default=0.0)
        if u in force_set or dep_rebuilt:
            needs_build[u] = True
            max_dep_olean_mtime[u] = float("inf")
        else:
            min_req_mtime = max(src_mtime_map[u], dep_mtime)
            if has_complete_artifacts(u, is_module_map[u], min_req_mtime):
                needs_build[u] = False
                max_dep_olean_mtime[u] = mod_to_olean(u).stat().st_mtime
            else:
                needs_build[u] = True
                max_dep_olean_mtime[u] = float("inf")

    # 3. Compute bottom-level critical path height and milestone tier
    bottom_height: dict[str, int] = {}
    for u in reversed(topo_order):
        bottom_height[u] = 1 + max((bottom_height[v] for v in rev_deps[u]), default=0)

    def ancestor_closure(targets: list[str]) -> set[str]:
        s: set[str] = set()
        st = [t for t in targets if t in deps_of]
        while st:
            x = st.pop()
            if x in s:
                continue
            s.add(x)
            st.extend(deps_of[x])
        return s

    tier_sets = [
        ancestor_closure(["P.M92723"]),
        ancestor_closure(["P.M35315"]),
        ancestor_closure(["P.M26061"]),
        ancestor_closure(["Statements.AbcInequalityRationals", "Statements.AbcInequalityRationalsProved"]),
        ancestor_closure(["P.M10611"]),
    ]

    def priority_key(m: str) -> tuple[int, int, str]:
        tier = len(tier_sets)
        for idx, ts in enumerate(tier_sets):
            if m in ts:
                tier = idx
                break
        return (tier, -bottom_height[m], m)

    to_build = [m for m in topo_order if needs_build[m]]
    prebuilt_count = len(topo_order) - len(to_build)
    mem_mb, swap_mb = read_mem_status_mb()
    log(
        f"[START] Total DAG={len(topo_order)} | Prebuilt={prebuilt_count} | ToBuild={len(to_build)} "
        f"| MemAvail={mem_mb}MB | SwapFree={swap_mb}MB"
    )

    if not to_build:
        log("[DONE] Nothing to build.")
        return 0

    # 4. Dynamic priority-queue DAG execution with RAM-adaptive worker gating
    rem_deps = {m: sum(1 for d in deps_of[m] if needs_build[d]) for m in to_build}
    ready_heap: list[tuple[tuple[int, int, str], str]] = []
    for m, deg in rem_deps.items():
        if deg == 0:
            heapq.heappush(ready_heap, (priority_key(m), m))

    state_cond = threading.Condition()
    active_workers = 0
    completed_build = 0
    failed = False
    MAX_WORKERS = 2

    def compile_module(mod: str) -> tuple[int, float, str, str, list[str]]:
        sf = mod_to_src(mod)
        of = mod_to_olean(mod)
        of.parent.mkdir(parents=True, exist_ok=True)
        # Remove stale artifacts before compiling
        base = str(of)[:-6]
        for ext in (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig"):
            p = pathlib.Path(base + ext)
            if p.exists():
                try:
                    p.unlink()
                except OSError:
                    pass

        cmd = [LEAN_BIN, "-j", "4", "-R", str(SRC_DIR)]
        if mod.startswith("Q."):
            cmd.extend(["-DautoImplicit=true", "-DrelaxedAutoImplicit=true"])
        else:
            cmd.extend([
                "-DautoImplicit=false",
                "-DrelaxedAutoImplicit=false",
                "-DmaxSynthPendingDepth=3",
            ])
        cmd.extend(["-o", str(of), str(sf)])

        t0 = time.time()
        proc = subprocess.run(cmd, cwd=str(ROOT), env=env, capture_output=True, text=True)
        dt = time.time() - t0
        return proc.returncode, dt, proc.stdout, proc.stderr, cmd

    def worker_loop(worker_id: int) -> None:
        nonlocal active_workers, completed_build, failed
        while True:
            with state_cond:
                while not failed and not ready_heap:
                    if completed_build >= len(to_build):
                        return
                    state_cond.wait(timeout=0.5)
                if failed or completed_build >= len(to_build):
                    return

                # Adaptive RAM gating so we never thrash swap
                while not failed:
                    mem_avail, _ = read_mem_status_mb()
                    can_run = (
                        active_workers < 2
                        or (active_workers == 2 and mem_avail >= 1500)
                        or (active_workers == 3 and mem_avail >= 2600)
                    )
                    if can_run:
                        break
                    state_cond.wait(timeout=0.5)

                if failed or not ready_heap:
                    continue

                _, mod = heapq.heappop(ready_heap)
                active_workers += 1

            rc, dt, out, err, cmd = compile_module(mod)

            with state_cond:
                active_workers -= 1
                if rc != 0:
                    failed = True
                    log(
                        f"\n[FAIL] {mod} (rc={rc} in {dt:.1f}s)\n"
                        f"  CMD: {' '.join(cmd)}\n"
                        f"  STDOUT:\n{out}\n"
                        f"  STDERR:\n{err}\n"
                    )
                    state_cond.notify_all()
                    return

                completed_build += 1
                done_now = completed_build
                for child in rev_deps[mod]:
                    if child in rem_deps:
                        rem_deps[child] -= 1
                        if rem_deps[child] == 0:
                            heapq.heappush(ready_heap, (priority_key(child), child))

                elapsed = time.time() - t_start
                rate = (done_now / elapsed) * 60.0 if elapsed > 0 else 0.0
                rem = len(to_build) - done_now
                eta_min = rem / rate if rate > 0 else 0.0

                if mod in REPORT_MILESTONES:
                    mem_m, swap_m = read_mem_status_mb()
                    extra = f"\n  STDOUT: {out.strip()}" if out.strip() else ""
                    if err.strip():
                        extra += f"\n  STDERR: {err.strip()}"
                    log(
                        f"[MILESTONE] {mod} PASS in {dt:.1f}s "
                        f"({done_now}/{len(to_build)}, total {prebuilt_count + done_now}/{len(topo_order)}, "
                        f"elapsed={elapsed/60:.1f}m, rate={rate:.1f}/min, ETA={eta_min:.1f}m, "
                        f"MemAvail={mem_m}MB, SwapFree={swap_m}MB){extra}"
                    )
                elif done_now % 50 == 0 or done_now == len(to_build):
                    mem_m, swap_m = read_mem_status_mb()
                    log(
                        f"[PROGRESS] {done_now}/{len(to_build)} built "
                        f"(total {prebuilt_count + done_now}/{len(topo_order)}) | "
                        f"last={mod} ({dt:.1f}s) | active={active_workers+1} | "
                        f"rate={rate:.1f}/min | elapsed={elapsed/60:.1f}m | ETA={eta_min:.1f}m | "
                        f"MemAvail={mem_m}MB | SwapFree={swap_m}MB"
                    )

                state_cond.notify_all()

    threads = [threading.Thread(target=worker_loop, args=(i,), daemon=True) for i in range(MAX_WORKERS)]
    for t in threads:
        t.start()
    for t in threads:
        t.join()

    total_min = (time.time() - t_start) / 60.0
    if failed:
        log(f"[ABORTED] Build failed after {total_min:.2f} min ({completed_build}/{len(to_build)} built).")
        log_fh.close()
        return 1

    log(
        f"[SUCCESS] All {len(to_build)} remaining modules built cleanly in {total_min:.2f} min! "
        f"(Total verified DAG: {len(topo_order)}/{len(topo_order)} modules)."
    )
    log_fh.close()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
