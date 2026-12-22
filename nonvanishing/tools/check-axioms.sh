#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export QUADRATIC_PROOF_GRAPH="$tmp/proofgraph.tsv"
lake env lean tools/ProofGraph.lean
{
  echo 'import QuadraticTwists'
  tail -n +2 docs/Final.tsv | awk '{print "#print axioms "$2}'
} > "$tmp/Selected.lean"
lake env lean "$tmp/Selected.lean" > "$tmp/selected.txt"
python3 tools/proof_graph.py "$tmp"
cmp "$tmp/per-theorem.tsv" verification/per-theorem.tsv
