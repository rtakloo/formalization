# Scope of the relative proof

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, 13 December 2026, 18:02 CST. See the [38 original statements](Claims.md), [external results](External.md), [elaborated Lean statements](../verification/statements.txt) and [selected input structures](../verification/inspection.log).

**The relative formalization is incomplete.** A relative proof may use the hypotheses of the statement, general standard facts and the relevant results of other authors. Premises asserting further steps of this article count as unfinished work. A theorem count includes supporting lemmas, alternate formulations and conditional implications. The count gives no completion percentage.

## What to inspect first

- [TraceBounds](proofs/TraceBounds.md) proves the two uniform estimates of Theorem 2.1, the following pointwise estimate and both cases of Lemma 2.2. The mixed constants can depend on the fixed pair.
- [FiniteBounds](../QuadraticTwists/FiniteBounds.lean) gives the lattice and character estimates in Lemmas 3.1 and 7.1. Both are proved from Lean and Mathlib. [StationaryPhase](proofs/StationaryPhase.md) covers Lemma 6.1 relative to the general analytic inputs.
- [Theorem 1.4](proofs/SingleDensity.md) is proved at $(\log K)^{-1/2-\varepsilon}$ in both counts. `Sieve.lemma_10_1` gives the uniform exceptional-mass estimate. `Sieve.taper_cost_raw` controls the mean-square smoothing error.
- [Corollary 1.5](proofs/LocalConditions.md) gives the continuous and box bounds. [Lemma 11.1](proofs/EulerTruncation.md) proves the local weight comparison for every finite prime set.
- [LocalMoments](../QuadraticTwists/LocalMoments.lean) proves the individual limits of (12.2) for continuous local tests, including the limiting integral. [PairSize](proofs/PairSize.md) reduces both strict size conditions of Theorem 1.1 to the mixed covariance and projected estimates.
- [RankTail.simple_zeros](../QuadraticTwists/RankTail.lean) derives 37/64 under the coefficient limits, typical estimates and other displayed inputs. The conditional proof of exponential decay includes n = 0.

## Coverage by argument

| Paper | Checked work | Main remaining work |
|---|---|---|
| §§1–2 | The populations, characters and continued twists. [TraceBounds](proofs/TraceBounds.md) gives all four estimates. | Construction of the initial arithmetic data from a bare weight and conductor is outside these relative proofs. |
| §3 | [Lattice](proofs/Lattice.md) proves both signs, with [differencing](proofs/Differencing.md) and the [first derivative estimate](proofs/FirstDerivative.md) supplied internally. | The application to the leading sums is checked. |
| §4 | The general first moment accommodates q = 1. | The independent untwisted second-moment proof, including Lemma 4.1, is absent. |
| §5 | [Petersson](proofs/Petersson.md), [Mellin estimates](proofs/SmoothMellin.md), [square trace](proofs/SquareTrace.md), [Gauss data](proofs/Poisson.md), [double Poisson](proofs/DoublePoisson.md), [Bessel complement](proofs/Complement.md), [Euler–Maclaurin](proofs/EulerZero.md), [residue](proofs/DiagonalMellin.md) and [finite truncation](proofs/FiniteTrace.md). | The application to §6 is checked. The version with separate periods in §20 needs its own argument. |
| §§6–9 | [Stationary phase](proofs/StationaryPhase.md), [character decomposition](proofs/Primary.md), [signed reindexing](proofs/ScaledIndex.md), [Möbius sums](proofs/MobiusBox.md) and [uniform costs](proofs/ScaledCost.md) establish the [tested bounds](proofs/TraceBounds.md). | The proof estimates the leading sum directly. The older packet representations are unused. |
| §§10 and 12 | [Normalizers](proofs/Mollifier.md), [tested first moment](proofs/Linear.md), [sharp moments](proofs/SharpDensity.md), [smoothing and typical size](proofs/SingleDensity.md), [local bounds](proofs/LocalConditions.md) and [shifted convolutions](proofs/MixedSeries.md). | For unequal twists prove mixed Euler-product matching, summability and covariance. The finer varying scale after Lemma 10.1 is separate. |
| §11 | [Transfer](proofs/Transfer.md), [exact local comparison](proofs/EulerTruncation.md), [Sato–Tate density](proofs/SatoDensity.md) and [two vertical laws](proofs/VerticalLaws.md). | The specialized external trace and norm formulas still require a source-normalization check for an independent arithmetic audit. |
| §§13–15 | Intersection on general probability spaces, projection integrals, strict separation, finite detector identities, explicit projection polynomials and the conditional joint deduction. | Prove the arithmetic detector comparison, correlation, fourth and third moment estimates, and remove the local tests. |
| §§16–18 | [Gaussian comparisons](proofs/Gaussian.md) include positive tilts, polarization, conditioning and logarithmic upper and lower estimates. | Prove independent model and arithmetic mixed moments, smoothing, tails and the local approximation. Complete the interval and measure changes. |
| §§19–20 | [Span and plus space](proofs/Span.md), list estimates, [exceptional pairs](proofs/Exceptions.md), finite large-value inequalities and [resonance](proofs/Resonance.md). | Realize arithmetic rows. Prove the pairwise moment and leakage inputs for fixed lists, the moving-conductor estimates, the uniform mixed trace and the resonator estimates. |
| §21 | [Rank and residue](proofs/Rank.md) and [RankTail](proofs/RankTail.md) prove derivative algebra, Legendre optimization, the Chebyshev tail and simple-zero implication. | Prove the differentiated trace asymptotics and typical estimates in `Residue.CoefficientLimits`. Complete arithmetic transfer. |
| §§22–30 | [Hilbert](proofs/Hilbert.md) includes bandwidth selection, conditional box bounds, mass conversion and sign halving. | Build the automorphic data, local tests and three traces, regular-orbit analysis, ideal sums and the adjoint comparison. Deduce the arithmetic specializations. |

## Resume the simultaneous nonvanishing proof

1. Start with [PairSize](../QuadraticTwists/PairSize.lean). For each fixed positive truncation prove the mixed limit `Cov R μ (LeftV R P) (RightV R P) 1`. Use [MixedSeries](proofs/MixedSeries.md) and the common-period mixed trace. The two marginal limits do not determine this covariance.
2. Prove the fields of [ProjectedEstimates](../QuadraticTwists/Projected.lean) for those same laws. In particular, the detector correlations and higher moments need arithmetic proofs. A calculation only for unweighted local tests would still require passage to the clipped laws.
3. The [nonzero](../QuadraticTwists/PairMoments.lean) and [strict size](proofs/PairSize.md) deductions then apply. The latter uses two separate bounds on the missed absolute first moments. The mixed trace for fixed characters uses $Z=Q^2v$. Section 20 needs a distinct calculation with $Z=q_1q_2v$ and uniformity for varying conductors.
