# Nonvanishing of quadratic twists in Lean 4
**15 December 2026.** See the repository recovery record and updated claim register for current results. Older progress notes below describe earlier checkpoints.

Relative formalization in progress of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, 13 December 2026, 18:02 CST, 92 pages. The SHA-256 of the source PDF is `97af9a2a9aa4ede0ae20f226aca04f4a49496a13b44aba4ba7ec8915b33cb4ca`.

**Scope.** The 430 Lean modules contain 3,714 indexed public results. Of [38 numbered manuscript statements](docs/Claims.md), 20 have relative proofs, 6 have conditional deductions, 5 have partial proofs and 7 are open. These counts describe coverage and do not measure the work remaining.

**Corollary 1.3.** [Plus eigenlines](docs/proofs/PlusSpace.md) transfers Theorem 1.1 to both half-integral weight spaces using the Kohnen correspondence, the coefficient formulas and the action at index zero.

**Theorem 1.4.** For $0\le\delta<1/2$, $q\le M K^\delta$ and every fixed positive $\varepsilon$, [SingleDensity.lean](QuadraticTwists/SingleDensity.lean) proves that the ordinary fraction and unnormalized harmonic mass of forms with $|L_f|\ge(\log K)^{-1/2-\varepsilon}$ are both at least $(1-2\delta)/(4+\delta)-o(1)$. It gives $1/4$ for subpower conductors. This uses the [trace bounds](docs/proofs/TraceBounds.md), the [sharp moments](docs/proofs/SharpDensity.md) and [both smoothing estimates](docs/proofs/SingleDensity.md). The relative hypotheses are visible in `Sieve.density_from_formulas`.

**Corollary 1.5.** [LocalConditions.lean](QuadraticTwists/LocalConditions.lean) proves the two [local distributions and lower bounds](docs/proofs/LocalConditions.md) for every fixed finite set of primes. It includes continuous nonnegative tests, interval boxes and relative proportions within boxes of nonempty interior. [Lemma 11.1](docs/proofs/EulerTruncation.md) gives the exact finite-prime comparison.

**Proposition 12.1.** [MixedLimit.lean](QuadraticTwists/MixedLimit.lean) proves all five [mollified moments](docs/proofs/MixedLimit.md) for fixed distinct twists and continuous real local tests. [DetectorLimits.lean](QuadraticTwists/DetectorLimits.lean) proves [equations (14.1)–(14.2)](docs/proofs/DetectorLimits.md) at $\theta=3333/10000$. The product-character estimates use Davenport cancellation at rational frequencies.

**Theorem 1.1.** [Joint.theorem_1_1](QuadraticTwists/SemiPowers.lean) proves simultaneous nonvanishing and the strict size bound for two fixed admissible twists in both measures, with lower limit at least $10^{-16}$. The [proof guide](docs/proofs/PairReduction.md) explains the even moments, semiprime bounds and transfer. See the [exact hypotheses](verification/fixed-pair.log).

**Lemma 16.1.** [Intervals.lemma_16_1](QuadraticTwists/AllIntervals.lean) proves both limits for all six insertions when the twists are fixed and $0<a<1/3$. The [proof guide](docs/proofs/AllIntervals.md) explains how the bounded open rectangle criterion gives arbitrary intervals, including infinite endpoints, and lists the external inputs.

**Lemmas 14.1 and 16.2.** [The projection estimates](docs/proofs/VariableLength.md) hold for all fixed exponents strictly between zero and one third, including the cubic bounds and the conditional version on positive-mass rectangles.

**Section 20.1.** The [two-period mixed trace](docs/proofs/ProductPeriod.md) holds uniformly in both conductor orders for $q_1 q_2 r \le K^{1-\eta}$. The [ratio limit (20.2) and the whole-line majorant (20.3)](docs/proofs/DirichletRatio.md) are proved uniformly over nonexceptional characters of level at most K, from the explicit Hadamard input for primitive characters. The cross moment (20.4) and the later list estimates remain open, so Theorem 20.1 is still conditional.

**Theorem 1.2.** [The counting bound](docs/proofs/CountingWindows.md) holds for fixed distinct admissible twists, every open rectangle and every nonnegative continuous test on any fixed finite set of primes. The proof uses the [two logarithmic comparisons](docs/proofs/CentralWindows.md), including the central-value sign input. Both local laws and bounds within local interval boxes are available in `Intervals.window_laws`.

**Theorem 19.2.** [Prime vectors](docs/proofs/PrimeSpan.md) have bounded codimension for every fixed $0<α<1/2$. This proof uses the joint law.

**Theorem 19.1.** [Fixed lists and growing prefixes](docs/proofs/FixedList.md) have relative proofs for both measures. The prefix length can tend to infinity at any rate.

**Theorem 18.1.** [All three conclusions](docs/proofs/Theorem18.md) hold for both normalized measures with arbitrary fixed local tests as in the paper. The relative proof covers varying twists with $q\le M K^\delta$, $0\le\delta<1/2$. The localized second moment uses a nonnegative correction to handle oscillation of the conductor.

**What remains.** The later sections have additional outstanding claims. The [general and cited inputs](docs/External.md) are explicit hypotheses throughout, including specialized formulas for the change of measure.

- [Status and remaining work](docs/Status.md)
- [All 38 manuscript statements and their coverage](docs/Claims.md)
- [External inputs and bibliography](docs/External.md)
- [Selected hypotheses and axiom checks](verification/inspection.log)
- [Modules](QuadraticTwists/) and [theorem index with source lines](Theorems.tsv)
- [Elaborated statements and hypotheses](verification/statements.txt)
- [Proof dependencies](verification/dependencies.tsv) and [axiom audit](verification/audit.txt). The first column uses fully qualified theorem names. Columns 2–4 list names relative to the common `QuadraticTwists.` namespace.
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

The optional coverage check compares the rebuilt graph with the proof paths described above. It checks the use of both smoothing estimates, the two distinct trace arguments, the finite prime replacement proof and the arithmetic detector moments.

For individual `#print axioms` reports use `bash check.sh --individual`. To add modules, run `python3 tools/index.py` followed by `bash check.sh --record`. The graph traces proof and type constants, including private intermediates. It records project dependencies only.

The [initial distribution](distribution/) and [original coverage guide](docs/Initial.md) preserve the earlier 152-theorem version. The historical files predate a [correction to the functional equation at Gamma poles](docs/proofs/FirstMoment.md#correction-to-the-older-interface). Build the current source from this directory. The [build log](verification/build.log) records the clean baseline build with cached dependencies followed by incremental builds for the new modules. The [version record](verification/versions.txt) identifies the toolchain and the Chicago verification time.
