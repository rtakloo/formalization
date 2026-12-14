# Nonvanishing of quadratic twists in Lean 4

Relative formalization in progress of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, 13 December 2026, 18:02 CST, 92 pages. The SHA-256 of the source PDF is `97af9a2a9aa4ede0ae20f226aca04f4a49496a13b44aba4ba7ec8915b33cb4ca`.

**Scope.** Several arguments are complete relative to standard theorems. The main arithmetic results still have manuscript-specific hypotheses. The project does not yet derive the density bounds from the paper's initial data and external results alone.

The 131 Lean modules contain 2,070 indexed public theorems and lemmas. [StationaryPhase.lemma_6_1](docs/proofs/StationaryPhase.md) proves the oscillatory asymptotic uniformly in the two conductors and [StationaryPhase.equation_2_3](QuadraticTwists/StationaryPhase.lean) gives the pointwise square-moment error. Each uses explicit general analytic inputs. The [square](docs/proofs/Reduction.md) and [mixed](docs/proofs/MixedReduction.md) aggregate bounds still require the application of the lattice estimates to the actual leading sums.

The [uniform first moment](docs/proofs/FirstMoment.md), [lattice estimate](docs/proofs/Lattice.md), [mollifier normalization](docs/proofs/Mollifier.md) and [tested first moment](docs/proofs/Linear.md) are useful entry points. The [two-measure deductions](QuadraticTwists/BothMeasures.lean) make the residual assumptions of the nonvanishing assertions explicit.

- [Status and remaining work](docs/Status.md)
- [All 38 manuscript statements and their coverage](docs/Claims.md)
- [External inputs and bibliography](docs/External.md)
- [Selected hypotheses and axiom checks](verification/inspection.log)
- [Modules](QuadraticTwists/) and [theorem index with source lines](Theorems.tsv)
- [Elaborated statements and hypotheses](verification/statements.txt)
- [Proof dependencies](verification/dependencies.tsv) and [axiom audit](verification/audit.txt)
- [Detailed proof notes](docs/proofs/)

## Reproduce the checks

Run from this directory with Elan, Git, Bash and Python 3. The manifest pins Lean and Mathlib 4.19.0.

```bash
lake exe cache get $(grep -h '^import Mathlib\.' QuadraticTwists/*.lean | awk '{print $2}' | sort -u)
bash check.sh
lake env lean Inspect.lean
sha256sum -c SHA256SUMS
```

The first command needs network access on a fresh installation. The check builds the modules, verifies the index, reads all project theorems from Lean's environment, and runs Lean's transitive axiom collector over them. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. A theorem with explicit hypotheses can pass this check even when no proof has been supplied for its hypotheses.

For individual `#print axioms` reports use `bash check.sh --individual`. To add modules, run `python3 tools/index.py` followed by `bash check.sh --record`. The graph traces proof and type constants, including private intermediates. It records project dependencies only.

The [initial distribution](distribution/) and [original coverage guide](docs/Initial.md) preserve the earlier 152-theorem version. The historical files predate a [correction to the functional equation at Gamma poles](docs/proofs/FirstMoment.md#correction-to-the-older-interface). Build the current source from this directory. The [build log](verification/build.log) records all modules built from a clean project directory with cached dependencies. The build resumed after a workspace restart. The [version record](verification/versions.txt) identifies the toolchain and the Chicago verification time.
