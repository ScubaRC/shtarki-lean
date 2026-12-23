#!/usr/bin/env bash
# Build both papers in a clean directory. With --check, compare to the committed PDFs.
set -euo pipefail
case "$*" in
  ""|--check) ;;
  *) echo "Usage: bash scripts/build_mark_xiii_papers.sh [--check]" >&2; exit 2 ;;
esac
cd "$(dirname "$0")/../paper"
export SOURCE_DATE_EPOCH=1797984000 FORCE_SOURCE_DATE=1 TZ=UTC
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
papers=(two_field_cycle_holonomy_note adversarial_multi_agent_math_verification)
for paper in "${papers[@]}"; do
  for pass in 1 2 3; do
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error \
      -output-directory="$tmp" "$paper.tex" > "$tmp/$paper.run" ||
      { tail -50 "$tmp/$paper.run"; exit 1; }
  done
  if grep -E 'Warning|Overfull|Underfull|undefined' "$tmp/$paper.run"; then
    echo "Review the final LaTeX pass for $paper.tex" >&2
    exit 1
  fi
  if [[ "$*" == --check ]]; then
    cmp "$paper.pdf" "$tmp/$paper.pdf"
  fi
  echo "PASS $paper.pdf"
done
if [[ "$*" != --check ]]; then
  for paper in "${papers[@]}"; do
    cp "$tmp/$paper.pdf" "$paper.pdf"
  done
fi
