"""Check the standalone file and stage three modules for the pinned Mathlib tree.

Run with lake env python3 mathlib4_pr/check_standalone.py [--export NEW_DIRECTORY].
Both builds exclude the project's Lean library. The checked-in file is the only proof source.
"""

import argparse
import os
import re
import shutil
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "RationalQuarticReciprocityAndHolonomy.lean"
LIB = Path("Mathlib/NumberTheory/LegendreSymbol")
# The Lean options in Mathlib's lakefile at d13f23b7.
LINT = [
    "-Dpp.unicode.fun=true", "-DautoImplicit=false", "-DmaxSynthPendingDepth=3",
    "-Dweak.linter.unreachableTactic=false", "-Dweak.linter.mathlibStandardSet=true",
    "-Dweak.linter.style.header=true", "-Dweak.linter.checkInitImports=true",
    "-Dweak.linter.allScriptsDocumented=true", "-Dweak.linter.pythonStyle=true",
    "-Dweak.linter.style.longFile=1500",
]


def split_source(text):
    """Only the four private lemmas needed across module boundaries change visibility."""
    license_block, rest = text.split("import Mathlib.", 1)
    imports, rest = ("import Mathlib." + rest).split("/-!", 1)
    _, body = rest.split("set_option autoImplicit false", 1)
    first, rest = body.split("/-! ### Cyclotomic-free finite convolution Gauss–Jacobi engine -/")
    second, third = rest.split("private theorem vertex_quartic_regroup ")
    for name in ("two_ne_zero_zmod", "pm_one_eq_of_cast_zmod", "quadraticChar_cast_zmod",
                 "pow_half_symm_of_mod_four"):
        if first.count(f"private theorem {name} ") != 1:
            raise ValueError(f"Review the visibility of {name} in the split")
        first = first.replace(f"private theorem {name} ", f"theorem {name} ")
    parts = [
        ("GaussianPlaceReciprocity", "Gaussian quadratic reciprocity for even imaginary parts",
         first.strip() + "\n\nend GaussianInt"),
        ("RationalQuarticReciprocity", "Finite convolution and rational quartic reciprocity",
         "open Finset\n\nnamespace GaussianInt\n\n" + second.strip() + "\n\nend Nat.Prime"),
        ("NonsquareQuarticHolonomy", "Quartic holonomy on closed nonsquare walks",
         "open Finset\n\nnamespace Nat.Prime\n\nopen GaussianInt\n\n"
         "private theorem vertex_quartic_regroup " + third.strip()),
    ]
    header = imports.strip().replace("import ", "public import ")
    for module, title, content in parts:
        code = (f"{license_block}module\n\n{header}\n\n/-!\n# {title}\n-/\n\n"
                f"@[expose] public section\n\n{content}\n")
        yield LIB / (module + ".lean"), code
        header = f"public import Mathlib.NumberTheory.LegendreSymbol.{module}"


def overlay_mathlib(work, mathlib):
    """Lean resolves one root for Mathlib. Overlay just the new modules in a scratch tree."""
    src, dst = mathlib, work
    for i, part in enumerate(LIB.parts):
        src, dst = src / part, dst / part
        dst.mkdir()
        for entry in src.iterdir():
            if i + 1 < len(LIB.parts) and entry.name == LIB.parts[i + 1]:
                continue
            (dst / entry.name).symlink_to(entry)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, help="write checked sources to a new directory")
    args = parser.parse_args()
    source = SOURCE.read_text()
    imports = re.findall(r"^\s*(?:public\s+)?import\s+(\S+)", source, re.MULTILINE)
    if not imports or any(not name.startswith("Mathlib.") for name in imports):
        raise SystemExit(f"Only Mathlib imports are allowed: {imports}")
    if max(map(len, source.splitlines())) > 100:
        raise SystemExit("Standalone source exceeds 100 characters on a line")
    project = (HERE.parent / ".lake/build/lib/lean").resolve()
    paths = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    paths = [p for p in paths if p != project]
    mathlib, = [p for p in paths if (p / LIB / "JacobiSymbol.olean").is_file()]
    lean = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin/lean"
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, paths))}
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        shutil.copyfile(SOURCE, work / SOURCE.name)
        cmd = [lean, "-DwarningAsError=true"]
        subprocess.run([*cmd, SOURCE.name], cwd=work, env=env, check=True)
        print("PASS isolated Mathlib-only source", flush=True)
        overlay_mathlib(work, mathlib)
        env["LEAN_PATH"] = str(work) + os.pathsep + env["LEAN_PATH"]
        staged = list(split_source(source))
        for path, code in staged:
            target = work / path
            if target.exists() or target.with_suffix(".olean").exists():
                raise SystemExit(f"Upstream module name collision: {path}")
            target.write_text(code)
            subprocess.run([*cmd, *LINT, "-o", path.with_suffix(".olean"), path],
                           cwd=work, env=env, check=True)
            print(f"PASS {path} ({len(code.splitlines())} lines)", flush=True)
        if args.export:
            args.export.mkdir()
            (args.export / LIB).mkdir(parents=True)
            for path, code in staged:
                (args.export / path).write_text(code)


if __name__ == "__main__":
    main()
