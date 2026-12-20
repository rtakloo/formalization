# Handover, 20 December 2026, afternoon

## State

Clean tree, everything pushed to `main`.  Head is `7b3f28c`.  The audit
of that commit: **630 modules, 5058 public theorems**, transitive axiom
union `propext, Classical.choice, Quot.sound` only, **1185 checksums**
verified, no `sorry`, no `admit`, no new project axioms.  Sections 1-21
are in scope; §§22-30 (Hilbert modular forms) are out of scope by the
author's instruction of 17 December.

The only open obligation in §§1-21 is `SimpleZeroBridge.MixedTrace`.
`FirstCoefficients`, `MixedCoefficients` and `FirstTrace` are discharged.

## What the last four commits added (§21.1)

* `eb64fef` `RankResidueModel` -- the residue of the shifted diagonal is
  the coefficient of the archimedean model.
* `1e95030` `RankDiagonalValue`, `RankDiagonalInner` -- the inner series
  of one divisor pair, with the residue polynomial in the second slot, is
  the pairing `c_q T D_{j,k}` of the two residues, up to `(u/K)^m`.
* `3445e4f` `RankEulerZero`, `RankDiagonalWeight` -- the passage from the
  residue polynomial back to the second weight is the zero frequency
  `G = V_j(ux)(B_k(vx)-V_k(vx))/x`, and Euler-Maclaurin over the residues
  prime to the conductor costs `C (v/u) (v/K)^N`.
* `7b3f28c` `RankWeightData`, `RankDiagonalPairs` -- the `Data` record for
  the differentiated weight, isolated and monotone in its constant, and
  the sum of the inner series over the divisor pairs, which is
  `mixedDiagonal` less the integrals of the zero frequencies.

## The next step

`RankDiagonalPairs.diagonal_pairs` and
`RankMixedDiagonal.pair_split_coprime` now fit together.  The next module
should state the split of the mixed trace:

    |tracePair J (value J j) (value J k) r - mixedDiagonal J j k r
       + 4 α(r) c_q Σ_{uv=r} ∫_0^∞ G - Σ'_{(m,n)} (off-diagonal)|
      ≤ 4 Σ_{uv=r} (the errors of inner_weight),

from `pair_split_coprime` (premise `SecondStart.Hecke`, the two `Data`
records of `RankWeightData.data_pair`, and `off_summable`), `inner_eq`
and `diagonal_pairs`.  That is bookkeeping; after it the analytic work
left in §21.1 is

1. the Bessel identity at the zero frequency for the **differentiated**
   weight -- the analogue of `Complement.bessel_complement`, which turns
   the zero frequency of the dual sum into `+4 α(r) c_q Σ ∫ G` and
   cancels the term carried above.  The premise `Complement.DLMF` is
   already recorded and is reusable; the module will mirror
   `Complement.lean` with the modifier inserted into the kernel;
2. the off-diagonal in aggregate, through the double Poisson summation
   of §§6-7 with the differentiated weights.  The three §21 ingredients
   (`RankKernel`, `RankDyadic`, `RankSaddle`) are proved and not yet
   wired in; `Aggregate.Estimates` and `SaddleSum.main_bound` are the
   interfaces to meet;
3. the window summation with `Fits`, giving `TraceBound` and hence
   `MixedTrace J n`, then `mixed_all` mirroring
   `SimpleZeroResults.first_all`.

## Working notes that still hold

* `bash check.sh` (no exec bit), with `export PATH="$HOME/.elan/bin:$PATH"`.
* Run `tools/index.py` after every module edit and before `check.sh`;
  `tools/coverage.py` only after `check.sh --record`.
* Never two concurrent `lake` invocations.  A module build is 1-5 min,
  the full audit about 15; run the audit in the background.
* Coverage dependency names: the prefix is `QuadraticTwists.`, so
  `DiffTrace.V_high`, but `Arithmetic.RankFirst.afe`.
* `tools/report.py` rejects a `theorem` or `lemma` not at column 0.
* Regenerate `SHA256SUMS` **after** `git add`, from `git ls-files`.
* A verification record must import every module whose theorems it
  prints, and `#print axioms` needs the fully qualified name.
