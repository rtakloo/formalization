# Handover — §21.1, the mixed trace

State at commit `636da47e`, 606 modules, 4885 public theorems, axioms
`propext, Classical.choice, Quot.sound` only, no `sorry` and no project
axiom beyond the single documented premise `Exceptions.Ratio.Hadamard`.

## What was finished in this stretch

**(21.5), the mixed coefficient limits, is proved** and discharges the
`MixedCoefficients` obligation of Theorem 21.1 through
`SimpleZeroResults.mixed_coefficients_hold`.  The route is recorded in
`docs/proofs/RankCoefficients.md`: `mixed_exact` → `mixed_regroup` →
`config_limit` on the pure pairs, with `nonpure_config_tendsto`,
`overlap_tendsto` and `corr_pairs_tendsto` killing the other three
groups, and `config_value` identifying the limit with the test
coefficient.

**The mixed trace is split.**  `QuadraticTwists/RankMixedAFE.lean` and
`QuadraticTwists/RankMixedDiagonal.lean` carry the chain, documented in
`docs/proofs/RankMixedTrace.md`:

* `pair_series` — the mixed trace *is* the double series of the two
  approximate functional equations, against `tripleTrace`;
* `triple_hecke`, `triple_split` — the Hecke relation reduces each atom
  and splits it into its diagonal indicator and the first-moment
  off-diagonal term;
* `pair_inj`, `diagonal_mem`, `diagonal_indicator`, `diagonal_series` —
  a diagonal representation `m = bu`, `n = bv` with `uv = r` is unique,
  so the diagonal collapses onto the divisor pairs of `r` with one free
  variable;
* `diagonal_factor`, `alpha_sq`, `inner_coprime` — the twist characters
  multiply to `α(r)` and the square of the twist weight is the
  coprimality indicator;
* `diag_summable`, `offWeight_le`, `off_summable` — both series
  converge, the second by the divisor bound and the first-moment
  estimate;
* `mixed_split` — on `1 ≤ r ≤ K`, unconditionally,

      tracePair = 4·α(r)·Σ_{uv=r} Σ_{(b,q)=1} V(bu) W(bv)/b
                    + (a convergent off-diagonal series).

## What remains

`MixedTrace` is the last open obligation of §21.1 (the others are
`FirstCoefficients`, `MixedCoefficients`, `FirstTrace`).  Two tasks:

1. **Evaluate the inner series.**  `Σ_{(b,q)=1} V(bu) W(bv)/b` with the
   two differentiated weights is the manuscript's
   `Σ_{(m,q)=1} V_R(um) B_S(vm)/m`, whose value is
   `D_{R,S}(log u/T, log v/T)`.  Summed over the divisor pairs this is
   the `DiffTrace.eval j k (actual (K I) (T I) I.D.q j k) power` form
   that `SimpleZeroDivisors.mixedDiagonal` uses; `diagonal_pair` already
   relates `mixedDiagonal` to the divisor-pair sum of `pairFunctional`.
   The Mellin machinery is in place: `DiffTraceZeta` (`stripped`,
   `zeta_limit`), `DiffTraceLaurent`, `DiffTraceDouble` (`double_eq`,
   `D_coeff`), `DiffTraceJet` (`uvCoeff`, `coefficient_limit`) and
   `DiffTracePairing` (`pairing_limit`).  `Data.low` is the link between
   `V` and `DiffTrace.B`.

2. **Bound the off-diagonal series in aggregate** on the `Fits` range of
   `TraceBound`.  There is no arbitrary power saving here — the double
   series has length about `(Kq)²` — so the double Poisson summation of
   §§6–7 must be redone with the differentiated weights.  Three §21
   modules exist for exactly this and are so far imported by nothing:
   `RankKernel.lean` (the two differentiated weights in the double
   Poisson kernel), `RankDyadic.lean` (logarithmically weighted
   discarded boxes), `RankSaddle.lean` (common density for the
   differentiated saddle weights).  The undifferentiated analogues
   `TraceBounds.equation_2_1/2_4/2_4_square` concern `central J i`, not
   the derivative statistics, so they do not apply directly.

Everything downstream — `SimpleZeroPair.mixed_from_coefficients`,
`SimpleZeroReduction` — merely consumes the `TraceBound` hypothesis, so
discharging `MixedTrace` completes §21.1 and with it §§1–21.

## Working rules (unchanged)

`bash check.sh` (no executable bit) with
`export PATH="$HOME/.elan/bin:$PATH"`; `tools/index.py` before
`check.sh --record`, `tools/coverage.py` only after it; `tools/report.py`
rejects any `theorem`/`lemma` not at column 0; never run two `lake`
invocations at once; a docstring may not precede `include … in` or
`set_option … in`; new blocks go before the file's final `end`.  Each
commit carries a dated `verification/*.lean` with its log, regenerated
`SHA256SUMS` from `git ls-files`, and the audit numbers in the message.
Sections 22–30 are out of scope.

## Added after the Poisson port began

`RankWeightSmooth` proves what the port needed first: the differentiated
weight is smooth on the positive axis, since `vertical_diff`
differentiates the vertical Mellin integral under the integral and the
derivative is the next member of the family (`log_deriv`, `log_smooth`,
`weighted_smooth`, `weight_two`).  With it, `RankKernel.smooth` and
`RankKernel.smooth_cut` mirror `Kernel.smooth` and `Kernel.smooth_cut`
exactly.

The next step in that port is the radial majorant, `Kernel.major` and
its bound, integrability and modulus estimates.  A survey of what it
needs, so the next session does not have to repeat it:

* For **large** argument the bound is available: `weighted_bound` at
  `d = 0` gives `|weighted I T j a x| ≤ cap j · massAt a 0 ·
  envelope I 1 a · x^(-a)`, and `V_high` gives the same with the line
  moved, under the `GaussianShift` hypothesis that `RankFirstBound.uniform`
  already threads.
* For **small** argument the undifferentiated case moved the Mellin line
  to `a = 1/4`.  Here moving the line past zero replaces the weight by
  `weighted - B` (`move_line`, `V_low`), so the small-argument majorant
  needs a bound on the residue polynomial `B I T j x` itself, polynomial
  in `|log x|`.  `B_eq` writes it as `residue j (jet (arch (K I) I.D.q T))
  (log x / T)`, and `residue j f u = j! · convolution f (ec (-u)) j`, so
  the bound reduces to bounds on the jets of `arch`.
* Those jet bounds are a Cauchy estimate: `DiffTraceGamma.scaled_norm`
  and `arch_diff` give `arch` bounded and differentiable on the unit
  ball, so `|jet (arch …) i| ≤ (sup on a smaller ball)/r^i`.  **Mathlib
  v4.19.0 carries only the first-derivative Cauchy estimate**
  (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`); an iterated
  version has to be proved here, by iterating it on shrinking balls, or
  taken from the power-series coefficients.  This is the one genuinely
  missing analytic lemma on the Poisson side, and the natural next
  increment.

**Update.**  That missing lemma is now proved: `RankJetBound.jet_le` is
the iterated Cauchy estimate, `jet_geometric` the geometric growth of the
jets of any function holomorphic on the unit disc, `residue_le` the bound
on the residue polynomial of geometric jets, and `B_bound` the resulting
bound `|B I T j x| ≤ M·exp(|log x|/T)` on the residue polynomial of
§21.1.  The radial majorant can now be assembled: large argument from
`weighted_bound` and `V_high`, small argument from `V_low` together with
`B_bound`.
