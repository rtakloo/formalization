# Premises for the classical results

The broader regression suite checks **658 distinct declarations**. Its predicate list
has **75 entries**. It contains 31 external inputs, six bundles, 30 conditions,
seven internal proof steps appearing as parameters and one witness. See
[Final.tsv](Final.tsv) for the separate list of declarations used to compare the
article with Lean. The list includes supporting results.

The list is computed from [the premise dump](../verification/premises.tsv). The
algorithm collects project predicates in binder types and removes predicate
heads reached by iterating a rule on conclusion heads. One proof for some
arguments can remove a head for other arguments too. Conversely, proving existence
of a witness need not remove the head. This is a regression test. Quantifiers,
instantiations, data, raw equations and implicit analytic conventions must be
checked in the [elaborated types](../verification/statements.txt) and sources.
The [final audit](../verification/final.tsv) also tests the direct hypotheses
before this removal and records the internal names in each transitive proof.
An internal lemma can take a hypothesis which the caller supplies.

The previous 656 checks reported 77 names. Two configuration names
now fall out of the syntactic list. The proof `tapered_test` constructs
`Rank.Test` for the chosen smooth cutoffs. The lemma `jay_vanishPast`
then accounts for `RankProfile.VanishPast`. These predicates still occur
in earlier auxiliary statements. The former requires a smooth function
on the line vanishing from some c < a onwards, the latter a function
zero for every x ≥ a. This change in the count removes no external
mathematical input. Both final closed interval statements are checked
directly for absence of a cutoff hypothesis.

The earlier 633 checks omitted seven direct endpoints for §§2, 6 and 20.3.
The enlarged list also covers the specializations in §§20–21 and the polynomial
formula. The three newly reported heads are recorded below. The original
[claim register](Claims.md) retains the transcribed TeX for comparison.

| Predicate | Class | Note |
|---|---|---|
| `Arithmetic.StationaryPhase.Inputs` | bundle | `MellinBounds.Inputs` (proved by `inputs_hold`), `DoublePoisson.Formula` and `Active.Fourier`. |
| `Arithmetic.Sieve.SmallProduct.SW` | external | Reciprocal weights on (z,y] for primitive nonprincipal characters, possibly complex. See [External.md](External.md). |
| `Arithmetic.Sieve.SmallProduct.EulerAtOne` | external | Ordered Euler product for each real nonprincipal character, including imprimitive ones. See [External.md](External.md). |
| `Active.Fourier` | external | Recorded in [External.md](External.md). |
| `Arithmetic.Complement.DLMF` | external | Recorded in [External.md](External.md). |
| `Arithmetic.EulerZero.EulerMaclaurin` | external | Recorded in [External.md](External.md). |
| `Arithmetic.FirstMoment.External` | external | Recorded in [External.md](External.md). |
| `Arithmetic.MixedInput.AdditiveDavenport` | external | Recorded in [External.md](External.md). |
| `Arithmetic.Petersson.Inputs` | external | Recorded in [External.md](External.md). |
| `Arithmetic.RankFirst.Lau` | external | Recorded in [External.md](External.md). |
| `Arithmetic.RankZetaGrowth.ZetaGrowth` | external | Recorded in [External.md](External.md). |
| `Arithmetic.SecondStart.Hecke` | external | Recorded in [External.md](External.md). |
| `Arithmetic.Sieve.OrderedAtOne` | external | Recorded in [External.md](External.md). |
| `Arithmetic.Sieve.PrimeEstimates` | external | Recorded in [External.md](External.md). |
| `Arithmetic.Transfer.EichlerSelberg` | external | Recorded in [External.md](External.md). |
| `Arithmetic.Transfer.Ramanujan` | external | Recorded in [External.md](External.md). |
| `Arithmetic.Transfer.SymmetricSquare` | external | Recorded in [External.md](External.md). |
| `Arithmetic.Joint.LogTilt.CentralNonnegative` | external | Recorded in [External.md](External.md). |
| `Arithmetic.Joint.PrimeSpan.DyadicPrimes` | external | Recorded in [External.md](External.md). |
| `Gaussian.MethodOfMoments` | external | Recorded in [External.md](External.md). |
| `Arithmetic.Large.Cubic` | external | Recorded in [External.md](External.md). |
| `Arithmetic.Large.MertensAP` | external | Recorded in [External.md](External.md). |
| `Arithmetic.Large.Siegel` | external | Recorded in [External.md](External.md). |
| `Arithmetic.Large.Weight` | external | Recorded in [External.md](External.md). |
| `Arithmetic.Sieve.SmallProduct.Siegel` | external | Recorded in [External.md](External.md). |
| `ClassicalFour.BalkanovaFrolenkov` | external | Recorded in [External.md](External.md). |
| `Exceptions.Density` | external | Recorded in [External.md](External.md). |
| `DiffTrace.StirlingRatio` | external | Recorded in [External.md](External.md). |
| `DoublePoisson.Formula` | external | Recorded in [External.md](External.md). |
| `Exceptions.Ratio.Hadamard` | external | Recorded in [External.md](External.md). |
| `Lattice.FirstDerivative` | witness | `Lattice.firstDerivative` proves `∃ C, 1 ≤ C ∧ FirstDerivative C`; the predicate for a fixed `C` is a hypothesis only because the constant travels with it. |
| `RankTail.Bonnet` | external | Recorded in [External.md](External.md). |
| `Residue.Leibniz` | external | Recorded in [External.md](External.md). |
| `Arithmetic.MixedReduction.External` | bundle | `FirstMoment.External`, `SecondStart.Hecke`, `DoublePoisson.Formula`. |
| `Arithmetic.RankReduction.SplitInputs` | bundle | `RankFirst.Lau`, `Petersson.Inputs`, `Functional.RealCoefficients`, `SecondStart.Hecke`, `DoublePoisson.Formula`, `Complement.DLMF`, `RankZetaGrowth.ZetaGrowth`, `EulerZero.EulerMaclaurin` and `DiffTrace.StirlingRatio`. See [RankConstruction](../QuadraticTwists/RankConstruction.lean#L27). |
| `Arithmetic.SquareTrace.External` | bundle | `FirstMoment.External`, `SecondStart.Hecke`, `Complement.DLMF`, `DoublePoisson.Formula`, `EulerZero.EulerMaclaurin`, `DiagonalMellin.Inputs`. |
| `Arithmetic.StationaryPhase.Rank.Inputs` | bundle | `DoublePoisson.Formula`, `Active.Fourier`, `DiffTrace.StirlingRatio`; its `Frequency.RadialIBP`, `Frequency.Nonstationary` and `DiffTrace.GaussianShift` fields are theorems. |
| `Arithmetic.Transfer.Inputs` | bundle | Supplied by `Transfer.from_formulas` from Petersson, weight growth, positivity, Eichler–Selberg and the symmetric-square moment. |
| `Arithmetic.Joint.LogTilt.RankProfile.RankSeparated` | obligation | §21.1 lattice counting. Discharged in substance by `mixed_all_free`; carried only by the superseded `rank_theorem`, `derivative_theorem` and `mixed_all`. |
| `Arithmetic.ProductTail.IntegralBound` | obligation | ProductEstimate.lean, lines 34–66. The call to pointwise in mixed_trace supplies integral_bound with the chosen small exponent. |
| `Arithmetic.RankReduction.DiagonalBound` | obligation | The use in RankFree.lean, line 50, supplies diagonal_bound with the evenness of j+l. |
| `Arithmetic.RankReduction.ExpansionAt` | obligation | RankFree.lean, line 76, supplies expansion_at from StationaryPhase.Rank.Inputs. |
| `Arithmetic.RankReduction.RankConstruction` | obligation | §8 aggregate estimates for the differentiated error. Carried only by `rank_deduction`. |
| `Residue.CoefficientLimits` | obligation | Residue.conditional_rank is applied under tilted laws in rank_count and RankTail.lower_one. The caller provides clipped_coefficients via clips_of_modes. No such predicate occurs in the polynomial moment results, including polynomial_moments_smooth and polynomial_moments_continuous. |
| `Arithmetic.RankReduction.Separated` | obligation | §§8 and 21.1 lattice counting for the packet route. Carried only by `equation_rank`, `equation_rank_of_inputs` and `construct_of_expansion`, which nothing reached from the register calls. |
| `Arithmetic.CandidateTrace.Rank.Local` | configuration | For each retained active box at the prescribed scales, differentiated local data exist. See [RankCandidateExpansion](../QuadraticTwists/RankCandidateExpansion.lean#L74). |
| `Arithmetic.DyadicTail.Discard` | configuration | The discard condition on one window. |
| `Arithmetic.DyadicTail.Guard` | configuration | Modulus at most one, and discard where the weight is nonzero. |
| `Arithmetic.Functional.RealCoefficients` | configuration | The normalization of the instance: real coefficients at every index. |
| `Arithmetic.Joint.Cov` | configuration | Convergence of the weighted mean of the product to the specified value. See [Projected](../QuadraticTwists/Projected.lean#L88). |
| `Arithmetic.Joint.DetectorCorrelations` | configuration | The tested correlations of the detector pass. |
| `Arithmetic.Joint.DetectorPowers` | configuration | The high moments of the detector pass. |
| `Arithmetic.Joint.FiniteProfile` | configuration | For every ε > 0, the error at local index 1 is eventually at most ε/√idx uniformly over active indices. See [MovingCorrelations](../QuadraticTwists/MovingCorrelations.lean#L162). |
| `Arithmetic.Joint.Intervals.ComponentRows` | configuration | Upper bounds for prime fourth powers and semiprime third powers for both twists. See [CorrelationWindow](../QuadraticTwists/CorrelationWindow.lean#L20). |
| `Arithmetic.Joint.Intervals.DetectorRows` | configuration | The tested Wick rows of one window with the detector pair. |
| `Arithmetic.Joint.Intervals.RemainingRows` | configuration | The four mixed Wick rows and the bounds on the prime and semiprime components. See [PureWindow](../QuadraticTwists/PureWindow.lean#L15). |
| `Arithmetic.Joint.LinearGaussian.SquareTests` | configuration | The tested limits of one squared box. |
| `Arithmetic.Joint.PrimeMoment.Diffuse` | configuration | A square-summable envelope with infinitesimal entries on one prime set. |
| `Arithmetic.Joint.WalkTrace.Comparisons` | configuration | The three finite main-term comparisons of one quadratic product. |
| `Arithmetic.Joint.WalkTrace.Stable` | configuration | One such comparison, for a given pair of instances. |
| `Gaussian.Valid` | configuration | A rectangle whose sides clear the margin. |
| `General.Estimates` | configuration | Size, mixed, residual and cubic conditions on one sequence of experiments. |
| `Arithmetic.Joint.LogTilt.RankProfile.Atoms.Regular` | configuration | Nonnegative atomic weights supported on [0,a] with distribution functions converging uniformly to the identity there. See [RankQuadratureMeasures](../QuadraticTwists/RankQuadratureMeasures.lean#L8). |
| `Arithmetic.Joint.ProjectedEstimates` | configuration | The limits assumed of one projected pair. |
| `Arithmetic.RankDyadicTail.Data` | configuration | Size and range conditions on one discarded window, differentiated weights. |
| `Arithmetic.RankFirst.Data` | configuration | Size and range conditions for one differentiated first trace. |
| `Arithmetic.RankLiftBound.boundOn` | configuration | A polynomial bound on one strip. |
| `Arithmetic.RankUniform.Decay` | configuration | The envelope of one differentiated weight. |
| `Arithmetic.Sieve.Smoothing` | configuration | Vanishing mean-square approximation cost and exceptional-set control for the prescribed mollifier thresholds. See [Threshold](../QuadraticTwists/Threshold.lean#L98). |
| `CandidateBoxes.Local` | configuration | A piece realizes the integral and weight, or the weight is zero and the integral satisfies the allocated error bound. See [CandidateBoxes](../QuadraticTwists/CandidateBoxes.lean#L36). |
| `DoublePoisson.Window.Data` | configuration | Size conditions on one finite window. |
| `Exceptions.PairEuler.MovingPair.good` | configuration | The character is nonprincipal, ij ≤ K and the associated primitive L-function has no zeros in the specified closed disk about 1. See [CrossLimit](../QuadraticTwists/CrossLimit.lean#L34). |
| `Frequency.amplitude` | configuration | Support in the prescribed band and bounds on every iterated directional derivative of the oscillatory amplitude. |
| `SaddleGeometry.Active` | configuration | The active range of one grid box. |
| `SaddleSum.Candidate` | configuration | The candidate condition on one triple. |
