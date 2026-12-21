# Handover, 20 December 2026, evening (CST)

## State

Sections 1–20 are formalized and audited.  Section 21 has one open
obligation, `SimpleZeroBridge.MixedTrace`; §§22–30 (Hilbert modular) are
out of scope by the author's instruction of 17 December.

Pushed today, after `0bf48e4`:

* `fd7e152` §21: the zero frequency of the dual sum is the integral the
  diagonal carries — `RankZeroFrequency.{zero_integral, contribution,
  zero_frequency}`.
* `f459387` §21: the differentiated trace over the divisor pairs —
  the sign hypothesis of `contribution` generalized to
  `sign J.F J.D = (-1)^j` with `(-1)^(j+l)` on the integral, and
  `RankTraceDivisors.{zero_term, one_divisor, all_divisors}`.
* this commit — `RankSecondStart` and `RankOffLimit`, the §5 window for
  the two differentiated weights, ending in `exact_split` and
  `trace_split`.

## What `trace_split` says

For a trace index `r > 0`, with the two differentiated functional
equations as `RankFirst.Data` and the sign `(-1)^j`,

    tracePair(value_j, value_l, r)
      = 4 α(r) Σ_{u|r} Σ_i innerV(j, l, u, r/u, i)
        + zero(j, l, r)
        + oscillation(S, j, l, r),

where `innerV` is the coprime inner series the diagonal estimates of
`RankDiagonalWeight` and `RankDiagonalPairs` already control, `zero` is
the zero frequency of the dual sum (the integral `∫ G` the diagonal
carries, by `RankZeroFrequency`), and `oscillation` is the sum over the
nonzero frequencies of the double Poisson.

## Next steps, in order

1. Bound `oscillation`.  The §§6–7 interfaces are `Aggregate.Estimates`
   (fields `split`, `diagonal`, `error`, `count`, `moduli`, `boxes`),
   `SaddleSum.Expansion` with `summed_remainder`, `main_bound` and
   `weight_all`, and `MixedReduction.construct`.  The §21 inputs are
   `RankKernel.{integral_bound, summable_integrals}`, `RankSaddle.uniform`
   and `RankDyadic.dyadic_sum`.
2. Bound the diagonal remainder.  `RankDiagonalPairs.diagonal_pairs` and
   `RankDiagonalWeight.inner_weight` give the difference between the
   inner series and `mixedDiagonal` with explicit errors; what is left is
   to sum those errors over the divisor pairs and compare with
   `TraceBound`.
3. Conclude `MixedTrace J n` for one parity class, then `mixed_all`
   mirroring `SimpleZeroResults.first_all`
   (`SimpleZeroResults.index_parity` is the parity fact).

## Working notes

* `bash check.sh` (no exec bit), `export PATH="$HOME/.elan/bin:$PATH"`,
  never two `lake` invocations at once; full audit ≈ 15 min.
* `tools/report.py` rejects a `theorem` not at column 0; rerun
  `tools/index.py` after every module edit and before `check.sh`;
  `tools/coverage.py` only after `check.sh --record`.
* Coverage dependency names: `DiffTrace.V_high`, not
  `Arithmetic.DiffTrace.V_high`.
* A verification record must import every module whose theorems it
  prints, and `#print axioms` needs the fully qualified name.
* Regenerate `SHA256SUMS` after `git add`.
