#!/usr/bin/env bash
# Full Lean verification. Only dependency downloads and the mathlib cache persist.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
(
    cd lean
    elan toolchain install "$(cat lean-toolchain)"
    lake exe cache get
    python3 -u -B verify.py --keep "$work/build"
)
python3 -B checks/guards.py --lean
for group in signatures correspondence repeated; do
    args=()
    if [[ "$group" != signatures ]]; then args+=("--$group"); fi
    python3 -B checks/query.py "$work/build" "${args[@]}" > "$work/$group.log"
    cmp "$work/$group.log" "reports/$group.log"
done
python3 -B checks/catalogue.py --check --transcript "$work/signatures.log"
