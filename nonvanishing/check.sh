#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 tools/index.py --check
lake build
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lake env lean Dependencies.lean >"$tmp/environment.tsv"
lake env lean Statements.lean >"$tmp/statements.txt"
python3 tools/report.py "$tmp/environment.tsv" "$tmp"
if [ "${1:-}" = --record ]; then
    cp "$tmp"/{statements.txt,audit.txt,dependencies*.tsv} verification/
    lake env lean tools/Premises.lean >"$tmp/premises.tsv"
    cp "$tmp/premises.tsv" verification/
fi
python3 tools/premises.py
if [ "${1:-}" = --individual ]; then
    lake env lean Audit.lean >"$tmp/axioms.txt"
    python3 verify.py "$tmp/axioms.txt"
fi
