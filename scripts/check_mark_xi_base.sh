#!/usr/bin/env bash
# Reconstruct only the frozen release inputs in a disposable directory.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"

pin=952b4a94c0161f6b14a9c81d5d09706bf1523268
tag=$(git rev-parse --verify 'refs/tags/v1.0.1^{commit}')
if [[ "$tag" != "$pin" ]]; then
  echo "v1.0.1 moved from $pin to $tag" >&2
  exit 1
fi

baseline=$(mktemp -d)
trap 'rm -rf -- "$baseline"' EXIT
git archive "$pin" -- '*.lean' lean-toolchain lake-manifest.json | tar -x -C "$baseline"
manifest="$PWD/ci/v1.0.1.sha256"
(
  cd "$baseline"
  sources=(Shtarki*.lean)
  [[ ${#sources[@]} -eq 19 ]]
  LC_ALL=C sha256sum "${sources[@]}" | LC_ALL=C sort -k2 | diff -u "$manifest" -
)

# The patch is the sole allowed change to the 19 original Lean sources.
patch --batch --forward --fuzz=0 -s -d "$baseline" -p1 < patches/mark-xi-finite-rank.patch
for file in "$baseline"/Shtarki*.lean "$baseline"/lean-toolchain "$baseline"/lake-manifest.json; do
  cmp "$file" "${file##*/}"
done
echo "Verified v1.0.1 at $pin, all 19 source hashes, the v2 finite-rank patch and dependency pins."
