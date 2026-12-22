# The premise surface

Every predicate of the development that no theorem discharges, and that
some tracked endpoint takes as a hypothesis.  `tools/premises.py`
recomputes the list from `verification/premises.tsv` and fails if an
entry is missing from the table below, so a new premise cannot enter the
development unclassified.

`external` is a result from the literature, recorded with its statement,
conventions and source in [External.md](External.md).  `bundle` is a
structure whose fields are other premises.  `configuration` is a
condition on the objects of a statement, discharged where the statement
is applied, not an assumption about mathematics outside the paper.
`obligation` is an argument of the manuscript standing as a hypothesis;
each one names the theorems that carry it.  `witness` is a predicate the
development proves in existential form, the hypothesis carrying the
witness; the fixed point of `tools/premises.py` sees only the head of a
conclusion, so such a predicate is reported as a premise although the
mathematics is proved.

**Correction, 22 December 2026.**  `tools/premises.py` read the tracked
endpoints out of `tools/coverage.py` with a pattern that only understood a
prefix assigned a bare string literal.  Forty-nine endpoints whose names
are built from a prefix that is itself a concatenation, as in
`intervals = joint + "Intervals."`, or from a loop over literal suffixes,
were therefore skipped in silence, and eleven premises that those
endpoints carry — among them `Gaussian.MethodOfMoments` and
`Arithmetic.Joint.LogTilt.CentralNonnegative`, both genuine results from
the literature — never reached the surface.  The resolver now follows
chained prefixes and loop variables and *fails* on a name it cannot
resolve, rather than dropping it.  The surface grew from 54 to 65 and the
eleven are classified below; §§13–19 are where they live.

Two entries of the table of 21 December 2026 have since been discharged
in Lean: `Arithmetic.MellinBounds.Contour`, which was reached through the
bundle `Arithmetic.MellinBounds.Inputs`, is now
`MellinBounds.contour_holds`, and the bundle is `inputs_hold`.  Seven
more left the surface when the dump stopped unfolding Prop-valued
definitions; see the correction at the end of
[External.md](External.md).

| Predicate | Class | Note |
|---|---|---|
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
| `Arithmetic.MixedReduction.External` | bundle | `FirstMoment.External`, `SecondStart.Hecke`, `Complement.DLMF`, `DoublePoisson.Formula`. |
| `Arithmetic.RankReduction.SplitInputs` | bundle | `RankFirst.Lau`, `Petersson.Inputs`, `Functional.RealCoefficients`, and the inputs of §§5 and 20.  Its `DiffTrace.GaussianShift` and `DiffTrace.PolyShift` fields were removed: both are theorems. |
| `Arithmetic.SquareTrace.External` | bundle | `FirstMoment.External`, `SecondStart.Hecke`, `Complement.DLMF`, `DoublePoisson.Formula`. |
| `Arithmetic.StationaryPhase.Rank.Inputs` | bundle | `DoublePoisson.Formula`, `Active.Fourier`, `DiffTrace.StirlingRatio`; its `Frequency.RadialIBP`, `Frequency.Nonstationary` and `DiffTrace.GaussianShift` fields are theorems. |
| `Arithmetic.Transfer.Inputs` | bundle | Supplied by `Transfer.from_formulas`. |
| `Arithmetic.Joint.LogTilt.RankProfile.RankSeparated` | obligation | §21.1 lattice counting. Discharged in substance by `mixed_all_free`; carried only by the superseded `rank_theorem`, `derivative_theorem` and `mixed_all`. |
| `Arithmetic.ProductTail.IntegralBound` | obligation | A paper-specific obligation on the explicit grid of §12, so marked in its docstring. Carried only by `ProductTail.pointwise`. |
| `Arithmetic.RankReduction.DiagonalBound` | obligation | §21.1 differentiated diagonal. `diagonal_bound` proves it from premises; carried unconditionally only by `construct_of_expansion`. |
| `Arithmetic.RankReduction.ExpansionAt` | obligation | §21.1 retained expansion. `expansion_at` proves it from premises; carried by `equation_rank`, `equation_rank_free` and `construct_of_expansion`, not by the register endpoints. |
| `Arithmetic.RankReduction.RankConstruction` | obligation | §8 aggregate estimates for the differentiated error. Carried only by `rank_deduction`. |
| `Residue.CoefficientLimits` | obligation | §21 residue calculation: the analytic input left after the local matrix. Carried only by `Residue.conditional_rank`, whose name records that it is conditional. |
| `Arithmetic.RankReduction.Separated` | obligation | §§8 and 21.1 lattice counting for the packet route. Carried only by `equation_rank`, `equation_rank_of_inputs` and `construct_of_expansion`, which nothing reached from the register calls. |
| `Arithmetic.CandidateTrace.Rank.Local` | configuration | The inactive alternative for one candidate box. |
| `Arithmetic.DyadicTail.Discard` | configuration | The discard condition on one window. |
| `Arithmetic.DyadicTail.Guard` | configuration | Modulus at most one, and discard where the weight is nonzero. |
| `Arithmetic.Functional.RealCoefficients` | configuration | The normalization of the instance: real coefficients at every index. |
| `Arithmetic.Joint.Cov` | configuration | A named limit of one covariance. |
| `Arithmetic.Joint.DetectorCorrelations` | configuration | The tested correlations of the detector pass. |
| `Arithmetic.Joint.DetectorPowers` | configuration | The high moments of the detector pass. |
| `Arithmetic.Joint.FiniteProfile` | configuration | The unit local coefficient of one instance. |
| `Arithmetic.Joint.Intervals.ComponentRows` | configuration | The tested Wick rows of one window, components only. |
| `Arithmetic.Joint.Intervals.DetectorRows` | configuration | The tested Wick rows of one window with the detector pair. |
| `Arithmetic.Joint.Intervals.RemainingRows` | configuration | The tested Wick rows left after the detector pass. |
| `Arithmetic.Joint.LinearGaussian.SquareTests` | configuration | The tested limits of one squared box. |
| `Arithmetic.Joint.PrimeMoment.Diffuse` | configuration | A square-summable envelope with infinitesimal entries on one prime set. |
| `Arithmetic.Joint.WalkTrace.Comparisons` | configuration | The three finite main-term comparisons of one quadratic product. |
| `Arithmetic.Joint.WalkTrace.Stable` | configuration | One such comparison, for a given pair of instances. |
| `Gaussian.Valid` | configuration | A rectangle whose sides clear the margin. |
| `General.Estimates` | configuration | Size, mixed, residual and cubic conditions on one sequence of experiments. |
XREMOVEX A rectangle whose sides clear the margin. |
| `Arithmetic.Joint.LogTilt.RankProfile.Atoms.Regular` | configuration | Regularity of one jet on the band. |
| `Arithmetic.Joint.LogTilt.RankProfile.VanishPast` | configuration | A test vanishing from `a` on; `Rank.Test` gives it. |
| `Arithmetic.Joint.ProjectedEstimates` | configuration | The limits assumed of one projected pair. |
| `Arithmetic.RankDyadicTail.Data` | configuration | Size and range conditions on one discarded window, differentiated weights. |
| `Arithmetic.RankFirst.Data` | configuration | Size and range conditions for one differentiated first trace. |
| `Arithmetic.RankLiftBound.boundOn` | configuration | A polynomial bound on one strip. |
| `Arithmetic.RankUniform.Decay` | configuration | The envelope of one differentiated weight. |
| `Arithmetic.Sieve.Smoothing` | configuration | The mollifier estimates of §10 for one exceptional set. |
| `CandidateBoxes.Local` | configuration | The inactive alternative for one candidate box. |
| `DoublePoisson.Window.Data` | configuration | Size conditions on one finite window. |
| `Exceptions.PairEuler.MovingPair.good` | configuration | The large coordinates of one moving pair. |
| `Frequency.amplitude` | configuration | A scale factor of the plus space. |
| `Rank.Test` | configuration | The test family: smoothness, support, derivatives and decay. |
| `SaddleGeometry.Active` | configuration | The active range of one grid box. |
| `SaddleSum.Candidate` | configuration | The candidate condition on one triple. |
