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
