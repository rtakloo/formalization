#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
record=0
individual=0
for x in "$@"; do
    case "$x" in
        --individual) individual=1 ;;
        --record) record=1 ;;
        *) echo 'Usage: bash check.sh [--record] [--individual]' >&2; exit 2 ;;
    esac
done
python3 tools/index.py --check
lake build
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lake env lean Dependencies.lean >"$tmp/environment.tsv"
lake env lean -s65536 Statements.lean >"$tmp/statements.txt"
lake env lean tools/Premises.lean >"$tmp/premises.tsv"
python3 tools/report.py "$tmp/environment.tsv" "$tmp"
for f in "$tmp"/{statements.txt,audit.txt,dependencies*.tsv,premises.tsv}; do
    target="verification/$(basename "$f")"
    if ((record)); then cp "$f" "$target"; else cmp "$f" "$target"; fi
done
python3 tools/premises.py
python3 tools/coverage.py
if ((record)); then python3 tools/final.py --record; else python3 tools/final.py; fi
if ((individual)); then
    lake env lean -s65536 Audit.lean >"$tmp/axioms.txt"
    python3 verify.py "$tmp/axioms.txt"
fi
