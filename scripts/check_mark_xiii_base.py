"""Compare the checkout against the pinned Mark XII sources, even before commit."""

import subprocess
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BASE = "d849ddf05286239f4d570c4a509b8aac2e1ae602"
NEW = ["ShtarkiFrobeniusDescent", "ShtarkiEisensteinCubicHolonomy",
       "ShtarkiMultiLegLambdaAndMonodromy"]


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def roots(data):
    return tomllib.loads(data.decode())["lean_lib"][0]["roots"]


def main():
    if git("rev-parse", "refs/tags/v3.0.0^{commit}").decode().strip() != BASE:
        raise SystemExit(f"v3.0.0 no longer resolves to {BASE}")
    git("merge-base", "--is-ancestor", BASE, "HEAD")
    frozen = roots(git("show", f"{BASE}:lakefile.toml"))
    if len(set(frozen)) != 36 or roots((ROOT / "lakefile.toml").read_bytes()) != frozen + NEW:
        raise SystemExit("Expected all 36 frozen roots followed by the three Mark XIII roots")
    files = [f"{name}.lean" for name in frozen] + ["lake-manifest.json", "lean-toolchain"]
    changed = [f for f in files if (ROOT / f).read_bytes() != git("show", f"{BASE}:{f}")]
    if changed:
        raise SystemExit("Changed frozen v3.0.0 inputs: " + ", ".join(changed))
    print(f"PASS v3.0.0 at {BASE}, 36 byte-identical library files and both dependency pins")


if __name__ == "__main__":
    main()
