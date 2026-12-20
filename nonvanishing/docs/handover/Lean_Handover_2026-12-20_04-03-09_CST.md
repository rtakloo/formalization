# Handover: §21.1, the mixed trace after the Poisson port

**Date.** 20 December 2026, written by the agent.

**State.** 611 modules, 4936 public theorems, three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`); no `sorry`, no project
axiom beyond `Exceptions.Ratio.Hadamard`. Sections 1–20 are complete;
§§22–30 (Hilbert modular) are out of scope by the author's instruction.
§21 has one open obligation, `MixedTrace`, in
`QuadraticTwists/SimpleZeroBridge.lean`. `FirstCoefficients`,
`MixedCoefficients` and `FirstTrace` are discharged.

## What the mixed trace now rests on

The obligation is
`TraceBound J (fun k r => tracePair … - mixedDiagonal …)`: a weighted
average over `r ≤ R` bounded by `W·K^(-1/3+t)·q^(2/3)·√R`. The
arithmetic split is unconditional:

* `RankMixedDiagonal` (namespace `Arithmetic.RankMixed`) — `mixed_split`
  writes `tracePair` as the diagonal series
  `4α(r)·Σ_{uv=r} Σ_{(b,q)=1} V_j(bu)V_l(bv)/b` plus the off-diagonal
  double series against `offWeight`, with both series proved convergent
  (`diag_summable`, `off_summable`).

The analytic side of the off-diagonal is now built, in the order a
future agent will need it:

* `RankWeightSmooth` — the differentiated weights are smooth on the
  positive axis.
* `RankJetBound` — the iterated Cauchy estimate (Mathlib has only the
  first derivative), geometric growth of the jets of a function
  holomorphic on the unit disc, and `B_bound`, the resulting bound on the
  residue polynomial of §21.1.
* `RankKernel` — `V_near`, `V_far`, `V_power` for the weight; `major`,
  `major_cont`, `major_of_weight`, `major_integrable` for the radial
  majorant; `tensor`, `tensor_integrable`, `norm_eq`; then `measurable`,
  `integrable`, `modulus_bound`, `integral_bound`, `summable_integrals`.
  The standing hypotheses are `2 < T J` (near the origin) and
  `2(k+1) ≤ ell J` (away from it), plus `4 ≤ K J` where the quadratic
  Bessel bound is used.
* `RankApplyPoisson` (namespace `DoublePoisson.Rank`) — the pieces
  specific to the differentiated kernel of the double Poisson formula:
  `regular`, `integral_sum`, `zero_sum`, `original_sum`, `packet`,
  `packet_sum`, `boxes`; `original_absolute` discharges the absolute
  convergence, so `boxes_full` is unconditional; `square_boxes` keeps the
  zero frequency at the single modulus `q`, as the single twist of §21.1
  requires.
* `RankOffSeries` — `summand` (a lattice term is a Petersson term),
  `kernel_quad` (the quadratic vanishing of the Bessel factor supplies
  `c^(-2)`), `absolute` (the triple series), `per_indices` (the sum over
  the cusps is the Petersson error against the two weights).
* `RankTransform` — `wave`, `term`, `waves`, `part`, `oscillation` and
  `unweighted`: the pieces and then the moduli reassembled, leaving the
  lattice series minus the zero frequency once.

`RankSaddle.uniform` (the two-weight saddle estimate) and
`RankDyadic.dyadic_sum` were proved in earlier sessions and are still
imported by nothing.

## The remaining route, as the manuscript gives it

The manuscript proves (21.5)'s aggregate bound through the §9 pipeline,
and the generic end of that pipeline is already formalized and
weight-independent: `Aggregate.Estimates` (`split`, `diagonal`, `error`,
`count`, `moduli`, `boxes`) feeding `TraceError.mixed_deduction`, which
produces exactly `C·K^(-1/3+ε)·q^(2/3)·√R`. `MixedReduction.construct_of_expansion`
is the undifferentiated template: read it first. What is still missing
for the differentiated weights is

1. **The diagonal.** Mirror `MixedDiagonal`: partial summation with the
   bounded partial sums of `ψ` against the `L¹` norm of the derivative of
   `(V_j(ux)V_l(vx)-1)/x`, which is `O(max(u,v)/K)` by splitting at
   `K/max(u,v)`. That identifies the diagonal series with `mixedDiagonal`
   and gives `Estimates.diagonal`. For a single twist the manuscript says
   the diagonal and the zero frequency are evaluated together by §5 with
   the individual conductor, so the zero frequency of `square_boxes`
   belongs here, not in the oscillatory term.
2. **The saddle entries.** The analogues of `MixedReduction.raw`,
   `model`, `entry`, `residual` and of `Stationary`/`ExpansionAt`, with
   `RankSaddle.uniform` as the two-weight input and
   `SaddleSum.entry_bound` for `Estimates.error`.
3. **The boxes.** `Estimates.boxes` from `Lattice.trilinear` through the
   existing `MobiusBox`/`Reduction` machinery, with the differentiated
   weights in the amplitudes.
4. **The assembly.** `split_dual` for the differentiated error, then the
   `Expansion` record and `Estimates`, then `TraceBound`.

## Traps confirmed in this session

* `bash check.sh` (no executable bit), `export PATH="$HOME/.elan/bin:$PATH"`,
  `tools/index.py` before `check.sh`, `tools/coverage.py` only after
  `check.sh --record`, never two concurrent `lake` runs.
* `tools/report.py` rejects any `theorem` or `lemma` not at column 0.
* A theorem whose modulus `c` appears only under a `NeZero c` instance
  must be instantiated with `(c := c)` explicitly.
* `abs_mul` leaves a product of square roots under one absolute value.
* Assembled summability proofs exceed the default heartbeats; split them
  and add `set_option maxHeartbeats 1000000 in`, as eighteen other
  modules already do.
* `V J j (u*m)` with naturals elaborates as `V J j (↑u*↑m)`, which does
  not match `F_nat`'s `V J j ↑(u*m)`; write the cast of the product.

## Update: the diagonal, later the same day

Five further commits carried the diagonal of §21.1 from its model to the
contour. In order:

* `RankDiagonalZeta` — the arithmetic half of the match between the
  model's Laurent tower and the series. `sift_of` is the sieve of §5
  against an arbitrary value of the zeta series, `principal_zeta` removes
  the Euler factors at the primes dividing `q`, `incomplete_eq`
  identifies the stripped zeta function with the Dirichlet series of the
  residues prime to `q` on the right half plane, `pole_series`
  differentiates that series `b` times, and `lifted_series` concludes
  `lift (stripped q T) b z / z^(b+1) = T^(-b) Σ_{(m,q)=1} (log m)^b
  m^(-1-z/T) / (c_q T)` for `Re z > 0`. Only Mathlib's own Dirichlet
  series for `riemannZeta` is used.
* `RankDiagonalSum` — absolute convergence. `log_summable` is the series
  of the `b`-th power of the logarithm over the residues prime to `q`;
  `dterm_summable` adds the quadratic decay of the differentiated weight.
  `iterate_logMul` connects Mathlib's `logMul` iterate to multiplication
  by `(log m)^b`.
* `RankDiagonalLine` — the move to the contour. `dpacket` factors a
  summand on `Re z = 2`, `dpacket_eq` checks the factored form against
  the kernel at the product of the divisors, `dpacket_sum` sums the
  residues at a fixed height, `dmajor_summable` bounds the summands
  uniformly along the line, and `sum_line` exchanges the sum with the
  integral by dominated convergence.
* `RankDiagonalShift` — `PolyShift`, the contour identity of
  `GaussianShift` with the bound on the strip relaxed from a constant to
  a polynomial, which is what the zeta factor needs; `shift_of_poly`
  derives `GaussianShift` from it, so the bounded form is no longer an
  independent assumption.
* `RankZetaGrowth` — `ZetaGrowth`, polynomial growth of `(s-1)ζ(s)` on
  each fixed strip, with `euler_bound` and `incomplete_growth` proving
  the conductor dependence rather than assuming it.

Two premises were therefore added, both recorded in `docs/External.md`:
`DiffTrace.PolyShift` and `Arithmetic.RankZetaGrowth.ZetaGrowth`. Neither
carries arithmetic: one moves a line, the other is classical convexity.

**What the diagonal still needs.** Apply `PolyShift` to the integral of
`sum_line`. Concretely: write that integrand as `gaussianLine (j+b) p' 2
F'` with `p' h = j!/T^(j+b+1) (-1)^h/h!` for `h ≤ j/2` and zero beyond,
so that `evenKernel (j+b) p' z = modifier T j z / (T z)^(b+1)`; check
that `F' = factor · u^(-z) · lift (stripped q T) (T z) · c_Q T` is
analytic across the strip and of polynomial growth there, the growth of
the iterated derivatives coming from `ZetaGrowth` through the Cauchy
estimates of `RankJetBound`; read off the residue with
`DiffTrace.double_eq` and `B_split`; and bound the left line by `(u/K)^C`
as in `DiagonalMellin.negative`. Then the diagonal of the mixed trace is
`mixedDiagonal` up to the stated error, which is `Estimates.diagonal`.

**Amendment.** The kernel identity named above is now proved:
`RankDiagonalKernel.truncated` and `even_shifted` give
`evenKernel (j+b+1) (truncated T j b) z = modifier T j z / (T z)^(b+1)`,
and `line_eq` rewrites the integral of `sum_line` as
`gaussianLine (j+b+1) (truncated T j b) 2 (dnumerator J b u)`, with
`dnumerator` the analytic part. What remains is exactly: the hypotheses
of `PolyShift` for `dnumerator` across the strip, the residue from
`double_eq` and `B_split`, and the left-line bound.

## Update: the contour move for the diagonal is done

Four further commits (`d5447501`, `e6c60808`, `39888da1`, and this one)
close the analytic side of the diagonal.

* `RankStripGrowth` — `growthOn s t f`, closed under sums and products,
  carried to derivatives one unit narrower by the Cauchy estimate
  (`deriv_growth`), hence to the whole Laurent tower (`lift_growth`).
  `stripGrowth_of` restates it as the `stripGrowth` of `PolyShift`.
* `RankDiagonalGrowth` — `factor_growth` (the archimedean factor,
  bounded by the maximum of the envelope on the compact interval of real
  parts), `exp_growth` (the divisor), `growth_of_punctured`,
  `growth_scale`, `shift_pow`, `cQ_ne`, and `stripped_growth`, the
  arithmetic input, from `incomplete_growth` with a power `m` of the
  conductor fixed by the width of the strip.
* `RankNumeratorStrip` — `dnumerator_diff`, `dnumerator_growth`, and
  `diagonal_shift`: with `a < 0` inside the regularity of the Gamma
  factor, the integral of `sum_line` equals the integral on the line of
  real part `a` plus the Taylor sum of the numerator at the origin
  against the coefficients of the kernel.

`ZetaGrowth` was widened in the same step to strips `Re s ∈ [a,b]` of
finite width (`External.md` updated), because the tower's strip, scaled
by `T`, reaches right of `2`.  Nothing else consumed the old form.

### The two steps left on the diagonal

1. **The residue.** Identify the Taylor sum of `diagonal_shift` with
   `mixedDiagonal`.  `DiffTrace.double_eq` already writes the model as
   Taylor coefficients of `normalizedH T j * arch K q T * lift (stripped
   q T) b`, and `B_split` separates the two variables; `lifted_jet` and
   `D_coeff` connect the jets.  The work is matching the index
   bookkeeping: `gaussianCoeff (truncated T j b) n` against
   `uvCoeff j k b m n`, and the factor `4 * cq * T` of `mixedDiagonal`.
2. **The left line.** Bound `gaussianLine (j+b+1) (truncated T j b) a
   (dnumerator J b u)` by a power of `u/K`, as `DiagonalMellin.negative`
   and `power_decay` do in §5: on the line of real part `a < 0` the
   archimedean factor contributes `K^a` through `negative_envelope`,
   against `u^{-a}` from the divisor, so the whole is `(u/K)^{|a|}` up to
   constants.  That is `Aggregate.Estimates.diagonal`.

Then the saddle entries, `Estimates.boxes`, the `Expansion` record and
`TraceBound`, as the first handover lists.
