# Scope of the relative proof
**15 December 2026.** See the repository recovery record and updated claim register for current results. Older progress notes below describe earlier checkpoints.

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, 13 December 2026, 18:02 CST. See the [38 original statements](Claims.md), [external results](External.md), [elaborated Lean statements](../verification/statements.txt) and [selected input structures](../verification/inspection.log).

**Scope, 17 December 2026.** The author has set §§22-30, the Hilbert modular sections, outside the scope of this formalization. Section 21 is the last section in scope. The register entries for §§22-30 are unchanged: they record formal coverage, not intent, and the work listed for them is not being undertaken.

**Premise audit, 22 December 2026.** Every predicate that no theorem discharges, and that a tracked endpoint assumes, is listed and classified in [Premises.md](Premises.md): 54 of them, of which 19 are results from the literature, 5 bundle other premises, 23 are conditions on the objects of a statement, 6 are arguments of the manuscript standing as hypotheses, and one is proved in existential form.  The six obligations are confined to the superseded packet route of §§8 and 21.1 and to `ProductTail.pointwise`; no endpoint of the claim register assumes one.  Twelve of the literature inputs had no record in [External.md](External.md) and now have one.  `tools/premises.py` recomputes the list in `check.sh` and fails if a premise is unclassified or an external one is unrecorded, so a new premise cannot enter the development without a record.

The first audit, earlier the same day, reported 64 premises and five results of the development among them: the divisor bound, van der Corput differencing, the first derivative test and the two integration by parts inputs are theorems here, not assumptions.  `tools/Premises.lean` had unfolded Prop-valued definitions when it read a conclusion, so a theorem concluding one was not seen to discharge it.  The dump now uses `forallTelescope`; the five rows wrongly added to [External.md](External.md) have been removed, with the correction recorded there.

**The contour shift of §5 is proved.** `Arithmetic.MellinBounds.Contour` was a premise, reached through the bundle `MellinBounds.Inputs` by every Mellin estimate of §§5-9 and §21.  `MellinBounds.contour_holds` now proves it from Mathlib's Cauchy-Goursat theorem for a rectangle, the Gaussian factor killing the horizontal sides and `dslope` removing the pole when the target line lies to the left of the origin; see [ContourShift.md](proofs/ContourShift.md).  `inputs_hold` discharges the bundle, and the §21 theorems `equation_rank_free`, `equation_rank_of_inputs_free`, `mixed_all_free`, `rank_theorem_free`, `derivative_theorem_free` and `moments_free` no longer take it.  The higher-order shifts `DiffTrace.GaussianShift` and `DiffTrace.PolyShift` remain premises.

**The shift with a pole of order `j+1` is proved.**
`DiffTrace.GaussianShift`, the contour shift for `e^(s²) P(s²) F(s)/s^(j+1)`
with `deg P ≤ j/2`, was the premise behind every line move of §21.1.
`DiffTrace.shift_holds` now proves it, and the §21 theorems
`equation_rank_free`, `equation_rank_of_inputs_free`, `mixed_all_free`,
`rank_theorem_free`, `derivative_theorem_free` and `moments_free` no
longer take it, nor `Cost.DivisorBound`.  The residue is the Taylor
coefficient of order `j` of a product of three series, and Mathlib has
no Leibniz rule for `iteratedDeriv`, so `QuadraticTwists/TaylorCoeff.lean`
develops the coefficients as iterated difference quotients: the
expansion `Taylor.peel`, which is an identity with no hypothesis, its
uniqueness, and the Cauchy product that follows from the two, with
`Taylor.coeff_eq_deriv` reconciling them with `iteratedDeriv`.  The
contour argument then splits the integrand into `j+1` explicit poles,
integrated in closed form, and a remainder that is differentiable across
the strip and vanishes on the horizontal sides.  See
[GaussianShift.md](proofs/GaussianShift.md).

**The shift for a polynomially growing test function is proved.**
`DiffTrace.PolyShift`, which is what the §21.1 diagonal needs because its
integrand carries the zeta factor, relaxes the bound on the strip to
`‖F z‖ ≤ C(1+‖z‖^d)`.  `DiffTrace.polyshift_holds` proves it and
`shift_of_poly` recovers the bounded case, so the contour argument is
carried out once under the weaker hypothesis.  Only the integrability on
a line and the decay on the horizontal sides ever used the bound, and
both now go through `QuadraticTwists/PolyGauss.lean`, which weighs a
polynomial against `exp (-t^2)` from the single inequality
`x^m ≤ m^m e^x`: no compactness or supremum argument, and every constant
explicit.  The `GaussianShift` and `PolyShift` fields of
`RankReduction.SplitInputs` were removed, so that bundle no longer
carries a premise that is a theorem.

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
| §§1–2 | The populations, characters and continued twists. [TraceBounds](proofs/TraceBounds.md) gives all four estimates. [Corollary 1.3](proofs/PlusSpace.md) covers both plus spaces. | Construction of the initial arithmetic data from a bare weight and conductor is outside these relative proofs. |
| §3 | [Lattice](proofs/Lattice.md) proves both signs, with [differencing](proofs/Differencing.md) and the [first derivative estimate](proofs/FirstDerivative.md) supplied internally. | The application to the leading sums is checked. |
| §4 | The general first moment accommodates q = 1. | The independent untwisted second-moment proof, including Lemma 4.1, is absent. |
| §5 | [Petersson](proofs/Petersson.md), [Mellin estimates](proofs/SmoothMellin.md), [square trace](proofs/SquareTrace.md), [Gauss data](proofs/Poisson.md), [double Poisson](proofs/DoublePoisson.md), [Bessel complement](proofs/Complement.md), [Euler–Maclaurin](proofs/EulerZero.md), [residue](proofs/DiagonalMellin.md) and [finite truncation](proofs/FiniteTrace.md). | The application to §6 is checked. The version with separate periods in §20 needs its own argument. |
| §§6–9 | [Stationary phase](proofs/StationaryPhase.md), [character decomposition](proofs/Primary.md), [signed reindexing](proofs/ScaledIndex.md), [Möbius sums](proofs/MobiusBox.md) and [uniform costs](proofs/ScaledCost.md) establish the [tested bounds](proofs/TraceBounds.md). | The proof estimates the leading sum directly: `Scaled.main_bound` bounds the leading dual sum for two instances of one weight and any common period, from `Scaled.Factors`, which `Scaled.square_factors` supplies at cost `q^ε` and `Scaled.mixed_factors` at the fixed-period cost `Q^5`; `DualFinal.square_main` and `DualFinal.mixed_main` fit them to the two ranges. Neither tested bound assumes a separation. The older packet representations, and with them `Reduction.Separated` and `MixedReduction.Separated`, are unused: no theorem reached from `TraceBounds` depends on either. |
| §§10 and 12 | [Normalizers](proofs/Mollifier.md), [tested first moment](proofs/Linear.md), [sharp moments](proofs/SharpDensity.md), [smoothing and typical size](proofs/SingleDensity.md), [local bounds](proofs/LocalConditions.md) and [mixed moments](proofs/MixedLimit.md) via [finite prime replacements](proofs/MixedReplace.md). | The finer varying scale after Lemma 10.1 is separate. The alternative infinite two-variable expansion in §12 is bypassed. |
| §11 | [Transfer](proofs/Transfer.md), [exact local comparison](proofs/EulerTruncation.md), [Sato–Tate density](proofs/SatoDensity.md) and [two vertical laws](proofs/VerticalLaws.md). | The specialized external trace and norm formulas still require a source-normalization check for an independent arithmetic audit. |
| §§13–15 | Intersection, projection integrals, finite coefficient profiles, [detector means and products](proofs/DetectorLimits.md) for the required length, [transfer](proofs/DetectorTransfer.md) and the [fixed-pair proof](proofs/PairReduction.md), including [the combined cubic bound](proofs/Conditional.md) at the chosen length. | [Lemma 14.1](proofs/VariableLength.md) covers the full range. |
| §§16–18 | [Gaussian comparisons](proofs/Gaussian.md) include positive tilts, polarization, conditioning and logarithmic upper and lower estimates. [Theorem 18.1](proofs/Theorem18.md) has a relative proof of all three bounds for both normalized measures. | [Lemma 16.2](proofs/VariableLength.md) covers the full range. |
| §§19–20 | [Span and plus space](proofs/Span.md), [Theorem 19.1](proofs/FixedList.md) in both measures, [Theorem 19.2](proofs/PrimeSpan.md) via the joint law, [exceptional pairs](proofs/Exceptions.md), finite large-value inequalities and [resonance](proofs/Resonance.md). [Uniform harmonic mixed moment (20.4)](proofs/ListCross.md) for finite local Hecke expansions, including the sharp cutoff. | Instantiate zero data and list estimates, including the counting transfer. Complete large-value and resonator estimates. |
| §21 | [Rank and residue](proofs/Rank.md) and [RankTail](proofs/RankTail.md) prove derivative algebra, Legendre optimization, the Chebyshev tail and simple-zero implication. [The coefficient limits](proofs/RankCoefficients.md) prove both (21.4) and (21.5) at every order: `first_coefficients_hold` discharges `FirstCoefficients` and `mixed_coefficients_hold` discharges `MixedCoefficients`. For (21.5) the route is `pair_power_tuples` (the exact mixed Taylor coefficient), `mixed_exact` (the two sides and the common squarefree index, correction removed exactly), `mixed_regroup` (pure pairs, pairs whose supports meet, shared-prime configurations, correction), `config_sum_split` and `config_limit` (the gated configurations converge with binomial counts), the three vanishing estimates `nonpure_config_tendsto`, `overlap_tendsto` and `corr_pairs_tendsto`, and `config_value` (the limit value is the test coefficient). All four obligations of §21.1 are discharged: `FirstTrace` through `first_all`, `FirstCoefficients` and `MixedCoefficients` through the coefficient limits, and `MixedTrace` through [`mixed_all`](proofs/RankMixedTrace.md), which runs the double Poisson route of §§6-7 with the two differentiated weights -- `lemma_rank` (the differentiated Lemma 6.1), `RankSplitDual` (the normalized split of the dual trace), `RankDiagonalBound.diagonal_estimate` (the differentiated diagonal) and `RankConstruction` (the aggregate estimates of §8).  `rank_theorem` and `derivative_theorem` in `RankFinal` state Theorem 21.1 and its rank-one application with none of the four left. [The lattice counting for the differentiated terms](proofs/RankSeparated.md) is now proved as well: the differentiated profile is the smooth profile of §6 against the same line times the bounded modifier of the differentiated kernel (`DiffTrace.move_line`, `Rank.V_eq`, `Rank.separation`), the Mellin line of §6 lies inside its strip because `log (K J) ≤ T J` (`Scaled.Rank.tilt_ge`), and the mass costs the two caps `cap j`, `cap l` of the fixed orders (`Rank.common_mass`). `SaddleMellin.gen_uniform` is the §6 transfer with the density as a parameter; `Scaled.Rank.main_bound` adds the lattice estimate of §8 and the cost absorption of §6, both weight-free. `rank_theorem_free` and `derivative_theorem_free` therefore state Theorem 21.1 and its rank-one application with no `RankSeparated` premise, carrying the premises of §§5-8 and 20-21 and the Mellin contour input of §§6-9. `moments_free` states Proposition 21.2, the two harmonic limits in the monomial form the rest of §21 uses, with none of the four obligations assumed; `Residue.identify` puts the mixed limit in the displayed shape and `Residue.conditional_rank` takes the polynomial combination with the Legendre optimization. | The differentiated trace asymptotics and `Residue.CoefficientLimits` are proved, through `clips_from_four`. What remains for the sections in scope is the standing caveat on `Transfer.from_formulas`, that its specialized expressions be checked against the source normalizations. The packet representations of `RankConstruction` are unused. |
| §§22–30 | [Hilbert](proofs/Hilbert.md) includes bandwidth selection, conditional box bounds, mass conversion and sign halving. | Build the automorphic data, local tests and three traces, regular-orbit analysis, ideal sums and the adjoint comparison. Deduce the arithmetic specializations. |

## From the fixed pair to Theorem 1.2

[Lemma 16.1](proofs/AllIntervals.md) has a relative proof for all six insertions, polynomial tests and all interval rectangles. [The conditional argument](proofs/Conditional.md) now handles positive limiting mass, signed detector insertions and simultaneous nonvanishing. [The five pure detector moments](proofs/DetectorFive.md) are proved, including their conditional versions. [The four mixed correlations](proofs/CorrelationWindow.md) now hold both with short-sum powers and under the conditional law. [The conditional fourth and third moments](proofs/JointCutoff.md) and the iterated cutoff bound are proved at θ = 3333/10000. [LogTilt.loglo and Intervals.harmonic_rays](proofs/CentralRays.md) supply the lower comparison and a harmonic bound on the actual central logarithms above two thresholds. [Equation (17.1) and the harmonic rectangle theorem](proofs/CentralWindows.md) use central-value nonnegativity as an explicit input. [Intervals.theorem_1_2](proofs/CountingWindows.md) completes the relative argument for counting probability with any fixed finite set of test primes. The proof of the fixed-pair result only needs the verified exponent in Lemma 16.2.

[Joint.theorem_1_1](../QuadraticTwists/SemiPowers.lean) displays the external inputs. The harmonic estimates at the required length are proved. See the [inspection log](../verification/fixed-pair.log) for the precise quantifiers.

The [uniform mixed trace](proofs/ProductPeriod.md) in §20.1 holds under the product-conductor restriction. The next step is to use the zero-density estimate and handle the Euler factors of imprimitive products before averaging over the list.
