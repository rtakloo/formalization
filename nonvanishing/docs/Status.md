# Scope of the relative proof

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, 13 December 2026, 18:02 CST. See the [38 original statements](Claims.md), [external results](External.md), [elaborated Lean statements](../verification/statements.txt) and [selected input structures](../verification/inspection.log).

**The relative formalization is incomplete.** A relative proof may use the hypotheses of the statement, general standard facts and the relevant results of other authors. Premises asserting further steps of this article count as unfinished work. A theorem count includes supporting lemmas, alternate formulations and conditional implications. The count gives no completion percentage.

## What to inspect first

- [TraceBounds](proofs/TraceBounds.md) proves the two uniform estimates of Theorem 2.1, the following pointwise estimate and both cases of Lemma 2.2. The mixed constants can depend on the fixed pair.
- [FiniteBounds](../QuadraticTwists/FiniteBounds.lean) gives the lattice and character estimates in Lemmas 3.1 and 7.1. Both are proved from Lean and Mathlib. [StationaryPhase](proofs/StationaryPhase.md) covers Lemma 6.1 relative to the general analytic inputs.
- [Theorem 1.4](proofs/SingleDensity.md) is proved at $(\log K)^{-1/2-\varepsilon}$ in both counts. `Sieve.lemma_10_1` gives the uniform exceptional-mass estimate. `Sieve.taper_cost_raw` controls the mean-square smoothing error.
- [Corollary 1.5](proofs/LocalConditions.md) gives the continuous and box bounds. [Lemma 11.1](proofs/EulerTruncation.md) proves the local weight comparison for every finite prime set.
- [Proposition 12.1](proofs/MixedLimit.md) proves all five limits for distinct fixed twists, including the unequal-twist covariance. [The pure detector estimates](proofs/DetectorLimits.md) cover (14.1)–(14.2) at the exponent needed in §15.
- [UnitProfile](proofs/UnitProfile.md) proves (14.3) for continuous tests at the required length and [Theorem 1.1](proofs/PairReduction.md) now includes the component power bounds.
- [RankTail.simple_zeros](../QuadraticTwists/RankTail.lean) derives 37/64 under the coefficient limits, typical estimates and other displayed inputs. The conditional proof of exponential decay includes n = 0.

## Coverage by argument

| Paper | Checked work | Main remaining work |
|---|---|---|
| §§1–2 | The populations, characters and continued twists. [TraceBounds](proofs/TraceBounds.md) gives all four estimates. | Construction of the initial arithmetic data from a bare weight and conductor is outside these relative proofs. |
| §3 | [Lattice](proofs/Lattice.md) proves both signs, with [differencing](proofs/Differencing.md) and the [first derivative estimate](proofs/FirstDerivative.md) supplied internally. | The application to the leading sums is checked. |
| §4 | The general first moment accommodates q = 1. | The independent untwisted second-moment proof, including Lemma 4.1, is absent. |
| §5 | [Petersson](proofs/Petersson.md), [Mellin estimates](proofs/SmoothMellin.md), [square trace](proofs/SquareTrace.md), [Gauss data](proofs/Poisson.md), [double Poisson](proofs/DoublePoisson.md), [Bessel complement](proofs/Complement.md), [Euler–Maclaurin](proofs/EulerZero.md), [residue](proofs/DiagonalMellin.md) and [finite truncation](proofs/FiniteTrace.md). | The application to §6 is checked. The version with separate periods in §20 needs its own argument. |
| §§6–9 | [Stationary phase](proofs/StationaryPhase.md), [character decomposition](proofs/Primary.md), [signed reindexing](proofs/ScaledIndex.md), [Möbius sums](proofs/MobiusBox.md) and [uniform costs](proofs/ScaledCost.md) establish the [tested bounds](proofs/TraceBounds.md). | The proof estimates the leading sum directly. The older packet representations are unused. |
| §§10 and 12 | [Normalizers](proofs/Mollifier.md), [tested first moment](proofs/Linear.md), [sharp moments](proofs/SharpDensity.md), [smoothing and typical size](proofs/SingleDensity.md), [local bounds](proofs/LocalConditions.md) and [mixed moments](proofs/MixedLimit.md) via [finite prime replacements](proofs/MixedReplace.md). | The finer varying scale after Lemma 10.1 is separate. The alternative infinite two-variable expansion in §12 is bypassed. |
| §11 | [Transfer](proofs/Transfer.md), [exact local comparison](proofs/EulerTruncation.md), [Sato–Tate density](proofs/SatoDensity.md) and [two vertical laws](proofs/VerticalLaws.md). | The specialized external trace and norm formulas still require a source-normalization check for an independent arithmetic audit. |
| §§13–15 | Intersection, projection integrals, finite coefficient profiles, [detector means and products](proofs/DetectorLimits.md) for the required length, [transfer](proofs/DetectorTransfer.md) and the [fixed-pair proof](proofs/PairReduction.md), including [the combined cubic bound](proofs/Conditional.md) at the chosen length. | Prove Lemma 14.1 for arbitrary admissible lengths, including (14.4). |
| §§16–18 | [Gaussian comparisons](proofs/Gaussian.md) include positive tilts, polarization, conditioning and logarithmic upper and lower estimates. [Theorem 18.1](proofs/Theorem18.md) has a relative proof of all three bounds for both normalized measures. | Extend Lemma 16.2 to all exponents in the paper. |
| §§19–20 | [Span and plus space](proofs/Span.md), [Theorem 19.1](proofs/FixedList.md) in both measures, [Theorem 19.2](proofs/PrimeSpan.md) via the joint law, [exceptional pairs](proofs/Exceptions.md), finite large-value inequalities and [resonance](proofs/Resonance.md). | Prove the moving-conductor estimates, the uniform mixed trace and the resonator estimates. |
| §21 | [Rank and residue](proofs/Rank.md) and [RankTail](proofs/RankTail.md) prove derivative algebra, Legendre optimization, the Chebyshev tail and simple-zero implication. | Prove the differentiated trace asymptotics and typical estimates in `Residue.CoefficientLimits`. Complete arithmetic transfer. |
| §§22–30 | [Hilbert](proofs/Hilbert.md) includes bandwidth selection, conditional box bounds, mass conversion and sign halving. | Build the automorphic data, local tests and three traces, regular-orbit analysis, ideal sums and the adjoint comparison. Deduce the arithmetic specializations. |

## From the fixed pair to Theorem 1.2

[Lemma 16.1](proofs/AllIntervals.md) has a relative proof for all six insertions, polynomial tests and all interval rectangles. [The conditional argument](proofs/Conditional.md) now handles positive limiting mass, signed detector insertions and simultaneous nonvanishing. [The five pure detector moments](proofs/DetectorFive.md) are proved, including their conditional versions. [The four mixed correlations](proofs/CorrelationWindow.md) now hold both with short-sum powers and under the conditional law. [The conditional fourth and third moments](proofs/JointCutoff.md) and the iterated cutoff bound are proved at θ = 3333/10000. [LogTilt.loglo and Intervals.harmonic_rays](proofs/CentralRays.md) supply the lower comparison and a harmonic bound on the actual central logarithms above two thresholds. [Equation (17.1) and the harmonic rectangle theorem](proofs/CentralWindows.md) use central-value nonnegativity as an explicit input. [Intervals.theorem_1_2](proofs/CountingWindows.md) completes the relative argument for counting probability with any fixed finite set of test primes. The proof of the fixed-pair result only needs the verified exponent in Lemma 16.2.

[Joint.theorem_1_1](../QuadraticTwists/SemiPowers.lean) displays the external inputs. The harmonic estimates at the required length are proved. See the [inspection log](../verification/fixed-pair.log) for the precise quantifiers.

The next extension within §14 is to vary the common length throughout the detector definitions and proofs. For §20 the common-period trace for a fixed pair remains insufficient. That application requires the calculation with $Z=q_1q_2v$ and uniformity in varying conductors.
