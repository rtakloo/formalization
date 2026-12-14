# Nonvanishing of quadratic twists in Lean 4

Relative formalization in progress of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, 13 December 2026, 18:02 CST, 92 pages. The SHA-256 of the source PDF is `97af9a2a9aa4ede0ae20f226aca04f4a49496a13b44aba4ba7ec8915b33cb4ca`.

**Scope.** Several arguments are complete relative to standard theorems. The main arithmetic results still have manuscript-specific hypotheses. The project does not yet derive the density bounds from the paper's initial data and external results alone.

- [Status and remaining work](docs/Status.md)
- [Modules](QuadraticTwists/) and [theorem index with source lines](Theorems.tsv)
- [Elaborated statements and hypotheses](verification/statements.txt)
- [Proof dependencies](verification/dependencies.tsv) and [axiom audit](verification/audit.txt)
- [Detailed proof notes](docs/proofs/)

## Reproduce the checks

Run from this directory with Elan, Git, Bash and Python 3. The manifest pins Lean and Mathlib 4.19.0.

```bash
lake exe cache get $(grep -h '^import Mathlib\.' QuadraticTwists/*.lean | awk '{print $2}' | sort -u)
bash check.sh
```

The first command needs network access on a fresh installation. The check builds the modules, verifies the index, reads all project theorems from Lean's environment, and runs Lean's transitive axiom collector over them. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. A theorem with explicit hypotheses can pass this check even when no proof has been supplied for its hypotheses.

For individual `#print axioms` reports use `bash check.sh --individual`. To add modules, run `python3 tools/index.py` followed by `bash check.sh --record`. The graph traces proof and type constants, including private intermediates. It records project dependencies only.

The [initial distribution](distribution/) and [original coverage guide](docs/Initial.md) preserve the earlier 152-theorem version. Build the current source from this directory.
