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
