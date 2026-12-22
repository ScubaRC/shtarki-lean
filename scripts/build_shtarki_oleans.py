#!/usr/bin/env python3
"""Parallel .olean builder for all 18 standalone Shtarki modules + ShtarkiMaster.lean (19 total)."""
import concurrent.futures
import hashlib
import os
import pathlib
import subprocess
import sys
import time

PZ_DIR = pathlib.Path(__file__).resolve().parents[1]
BUILD_DIR = PZ_DIR / "shtarki_build"
LAKE_BIN = os.environ.get("LAKE_BIN") or str(pathlib.Path.home() / ".elan/bin/lake")

MODULES = [
    "ShtarkiCoreSpec",
    "ShtarkiWaist",
    "ShtarkiTrackAlpha",
    "ShtarkiZornFreeDegree",
    "ShtarkiCastelnuovoSeveri",
    "ShtarkiAbcElementaryBridge",
    "ShtarkiNoPositiveCycle",
    "ShtarkiMatroidCNOTWall",
    "ShtarkiFanoBlockEngine",
    "ShtarkiLimitAndSylvesterBridge",
    "ShtarkiMultiCoinTowerVerdict",
    "ShtarkiSylvesterFunctor",
    "ShtarkiIncidenceToRosetta",
    "ShtarkiLiouvilleZornFree",
    "ShtarkiCycle4Rigidity",
    "ShtarkiCompletedGeometry",
    "ShtarkiChebyshevPrimeSieve",
    "ShtarkiAbcUpperWaistAndWitt",
]


def get_lake_env() -> dict[str, str]:
    res = subprocess.run(
        [LAKE_BIN, f"--dir={PZ_DIR}", "env", "python3", "-c", "import os, json; print(json.dumps(dict(os.environ)))"],
        capture_output=True,
        text=True,
        check=True,
    )
    import json
    env = json.loads(res.stdout.strip().splitlines()[-1])
    lean_path = env.get("LEAN_PATH", "")
    env["LEAN_PATH"] = f"{BUILD_DIR}:{lean_path}" if lean_path else str(BUILD_DIR)
    return env


def compile_one(mod: str, env: dict[str, str]) -> tuple[str, float, int, str, str]:
    src = PZ_DIR / f"{mod}.lean"
    olean = BUILD_DIR / f"{mod}.olean"
    t0 = time.time()
    proc = subprocess.run(
        [str(pathlib.Path.home() / ".elan/bin/lean"), "-o", str(olean), str(src)],
        cwd=str(PZ_DIR),
        env=env,
        capture_output=True,
        text=True,
    )
    dt = time.time() - t0
    return mod, dt, proc.returncode, proc.stdout, proc.stderr


def main() -> int:
    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    target_mods = sys.argv[1:] if len(sys.argv) > 1 else MODULES
    env = get_lake_env()
    # Adjust lean binary path from lake env PATH
    lean_bin = "lean"
    for p in env.get("PATH", "").split(os.pathsep):
        cand = pathlib.Path(p) / "lean"
        if cand.exists():
            lean_bin = str(cand)
            break

    def run_mod(mod: str):
        src = PZ_DIR / f"{mod}.lean"
        olean = BUILD_DIR / f"{mod}.olean"
        t0 = time.time()
        proc = subprocess.run(
            [lean_bin, "-o", str(olean), str(src)],
            cwd=str(PZ_DIR),
            env=env,
            capture_output=True,
            text=True,
        )
        dt = time.time() - t0
        return mod, dt, proc.returncode, proc.stdout, proc.stderr

    t_all = time.time()
    failures = 0
    run_master_after = (len(sys.argv) == 1)
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        futs = [pool.submit(run_mod, m) for m in target_mods]
        for fut in concurrent.futures.as_completed(futs):
            mod, dt, rc, out, err = fut.result()
            olean = BUILD_DIR / f"{mod}.olean"
            sz = olean.stat().st_size if olean.exists() else 0
            print(f"[{'OK' if rc == 0 else 'FAIL'}] {mod:34s} rc={rc} time={dt:5.1f}s olean={sz:,}B")
            if rc != 0 or err.strip():
                print("  STDERR:", err.strip()[:1500])
            if rc != 0 or len(target_mods) == 1:
                if rc != 0:
                    failures += 1
                if out.strip():
                    print("  STDOUT:\n" + out.strip()[:4000])
    if run_master_after and failures == 0:
        mod, dt, rc, out, err = run_mod("ShtarkiMaster")
        olean = BUILD_DIR / f"{mod}.olean"
        sz = olean.stat().st_size if olean.exists() else 0
        print(f"[{'OK' if rc == 0 else 'FAIL'}] {mod:34s} rc={rc} time={dt:5.1f}s olean={sz:,}B")
        if rc != 0 or err.strip():
            print("  STDERR:", err.strip()[:1500])
        if rc != 0:
            failures += 1
        if out.strip():
            print("  STDOUT:\n" + out.strip()[:4000])
    print(f"Total elapsed: {time.time() - t_all:.1f}s | failures={failures}")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
