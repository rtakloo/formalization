# Nonvanishing of quadratic twists in Lean 4

Relative formalization in progress of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, 13 December 2026, 18:02 CST, 92 pages. The SHA-256 of the source PDF is `97af9a2a9aa4ede0ae20f226aca04f4a49496a13b44aba4ba7ec8915b33cb4ca`.

**Scope.** The 175 Lean modules contain 2,308 indexed public theorems and lemmas. The [trace bounds](docs/proofs/TraceBounds.md) cover equations (2.1)–(2.4) relative to the stated general inputs, including both signs of the oscillatory phase, all gcd classes, and fixed pairs in either order.

The [sharp mollifier](docs/proofs/SharpDensity.md) gives the single-twist lower bound $(1-2\delta)/(4+\delta)$ in ordinary and harmonic counting for $q\ll K^\delta$ and $0\le\delta<1/2$. [SharpDensity.lean](QuadraticTwists/SharpDensity.lean) proves it for nonvanishing and for $|L_f|\ge(\log K)^{-3/2-\varepsilon}$. It gives $1/4$ for subpower conductors. The ordinary count uses explicit trace and symmetric-square hypotheses. The [harmonic nonzero result](QuadraticTwists/SharpLimits.lean) avoids these additional inputs.

**What remains.** Theorem 1.4 asks for $|L_f|\ge(\log K)^{-1/2-\varepsilon}$ for every positive ε. [HarmonicSmoothing.lean](QuadraticTwists/HarmonicSmoothing.lean) reduces this to the two harmonic estimates for the prescribed smooth cutoff. [PairMoments.lean](QuadraticTwists/PairMoments.lean) isolates the covariance and projection hypotheses that remain for simultaneous nonvanishing. The later sections have further open claims.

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

The optional coverage check compares the rebuilt graph with the proof paths described above. It also checks which endpoints depend on the smoothing hypothesis.

For individual `#print axioms` reports use `bash check.sh --individual`. To add modules, run `python3 tools/index.py` followed by `bash check.sh --record`. The graph traces proof and type constants, including private intermediates. It records project dependencies only.

The [initial distribution](distribution/) and [original coverage guide](docs/Initial.md) preserve the earlier 152-theorem version. The historical files predate a [correction to the functional equation at Gamma poles](docs/proofs/FirstMoment.md#correction-to-the-older-interface). Build the current source from this directory. The [build log](verification/build.log) records all modules built from a clean project directory with cached dependencies. The [version record](verification/versions.txt) identifies the toolchain and the Chicago verification time.
