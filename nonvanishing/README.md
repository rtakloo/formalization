# Nonvanishing of quadratic twists in Lean 4

Relative formalization in progress of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, 13 December 2026, 18:02 CST, 92 pages. The SHA-256 of the source PDF is `97af9a2a9aa4ede0ae20f226aca04f4a49496a13b44aba4ba7ec8915b33cb4ca`.

**Scope.** The 225 Lean modules contain 2,613 indexed public results. Of [38 numbered manuscript statements](docs/Claims.md), 10 have relative proofs, 13 have conditional deductions, 8 have partial proofs and 7 are open. These counts describe coverage and do not measure the work remaining.

**Theorem 1.4.** For $0\le\delta<1/2$, $q\le M K^\delta$ and every fixed positive $\varepsilon$, [SingleDensity.lean](QuadraticTwists/SingleDensity.lean) proves that the ordinary fraction and unnormalized harmonic mass of forms with $|L_f|\ge(\log K)^{-1/2-\varepsilon}$ are both at least $(1-2\delta)/(4+\delta)-o(1)$. It gives $1/4$ for subpower conductors. This uses the [trace bounds](docs/proofs/TraceBounds.md), the [sharp moments](docs/proofs/SharpDensity.md) and [both smoothing estimates](docs/proofs/SingleDensity.md). The relative hypotheses are visible in `Sieve.density_from_formulas`.

**Corollary 1.5.** [LocalConditions.lean](QuadraticTwists/LocalConditions.lean) proves the two [local distributions and lower bounds](docs/proofs/LocalConditions.md) for every fixed finite set of primes. It includes continuous nonnegative tests, interval boxes and relative proportions within boxes of nonempty interior. [Lemma 11.1](docs/proofs/EulerTruncation.md) gives the exact finite-prime comparison.

**What remains.** [PairSize.lean](QuadraticTwists/PairSize.lean) reduces the simultaneous strict threshold of Theorem 1.1 to the same mixed covariance and projection estimates as the nonzero case. These remain open. The later sections have additional outstanding claims. The project takes [standard and cited inputs](docs/External.md) as explicit hypotheses, including specialized formulas for the change of measure. No claim of an unconditional formalization is made.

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
bash check.sh --record
python3 tools/coverage.py
lake env lean Inspect.lean
sha256sum -c SHA256SUMS
```

The first command needs network access on a fresh installation. The check builds the modules, verifies the index, reads all project theorems from Lean's environment, and runs Lean's transitive axiom collector over them. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. A theorem with explicit hypotheses can pass this check even when no proof has been supplied for its hypotheses.

The optional coverage check compares the rebuilt graph with the proof paths described above. It checks that the exact-threshold endpoints use both proved smoothing estimates and the lower-level model, boundary and trace calculations.

For individual `#print axioms` reports use `bash check.sh --individual`. To add modules, run `python3 tools/index.py` followed by `bash check.sh --record`. The graph traces proof and type constants, including private intermediates. It records project dependencies only.

The [initial distribution](distribution/) and [original coverage guide](docs/Initial.md) preserve the earlier 152-theorem version. The historical files predate a [correction to the functional equation at Gamma poles](docs/proofs/FirstMoment.md#correction-to-the-older-interface). Build the current source from this directory. The [build log](verification/build.log) records all modules built from a clean project directory with cached dependencies. The [version record](verification/versions.txt) identifies the toolchain and the Chicago verification time.
