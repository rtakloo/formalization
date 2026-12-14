#!/usr/bin/env bash
# Run from a checkout with the pinned Lean toolchain and Mathlib.
set -euo pipefail
cd "$(dirname "$0")"
lake build
report=$(mktemp)
trap 'rm -f "$report"' EXIT
lake env lean Audit.lean | tee "$report"
python3 verify.py "$report"
