# Handover — 19 December 2026: §21.1, `MixedCoefficients`

## State

Repository clean at `df85b866` on `main`, pushed.  Last audit:
**604 modules, 4848 public theorems**, transitive axiom union
`Classical.choice, Quot.sound, propext` only, `exit=0`,
`shasum -a 256 -c SHA256SUMS` → 1091 files OK, 0 failures.
The only new trust assumption remains `Exceptions.Ratio.Hadamard`.

Sections 1–21 are in scope; §§22–30 (Hilbert modular) are out of scope by
the author's instruction of 17 December 2026.

Of the four obligations of §21.1 in `QuadraticTwists/SimpleZeroBridge.lean`,
`FirstCoefficients` and `FirstTrace` are discharged;
**`MixedCoefficients` is in progress** and **`MixedTrace` is untouched**.

## What (21.5) now has, in `QuadraticTwists/SimpleZeroMixedGate.lean`

The route from `pairFunctional … (power M N)` to its limit:

1. `mixed_exact` — the coefficient as `(-1)^(M+N)` times a sum over pairs
   of tuples `(c,e)` of a block product against
   `eval(...) - corrPairSet(...)`, over all pairs of subsets of the joint
   support.
2. `pair_inner_split` — the inner sum splits into the **main**
   configurations (no shared prime, covering the joint support) and the
   **overlap** ones.  `pair_main_cross_zero` kills the main part of a
   pair whose supports meet; `pair_main_value`, `main_pairs_reindex` and
   `pair_main_factored` factor the main part of a pure pair into the two
   pure products against a double subset sum.
3. `config_split`, `config_sum_split`, `tuple_gate_split`,
   `side_eq_tuple_base` — the configuration sum as four gated groups.
4. `side_uniform`, `side_prod_uniform`, `side_eval_limit`,
   `gate_block_limit` — one block converges to the window integral
   `∫₀^a tupleInt a m₁ (tupleInt a n₁ g) · tupleInt a m₂ (tupleInt a n₂ f)`.
5. `config_limit` — the blocks collapse into the binomial counts
   `C(M,s) C(N,t)` (via `sum_card_choose`, `card_sdiff_univ`).
6. The three error terms, all now proved to vanish:
   * pairs whose supports meet — `nonpure_config_le`,
     `nonpure_config_tendsto` (through `share_pair_tendsto`);
   * overlap configurations — `block_weight_le`, `overlap_config_le`,
     `overlap_tendsto`;
   * the `corrPairSet` correction — `corr_config_le`, `corr_pairs_tendsto`.
   The last two share the majorant `place_sum_weight_le` /
   `place_sum_weight_tendsto`, carried to pairs by
   `pair_place_sum_tendsto` and `sum_append`.
7. `tupleInt_collapse` — **the object of (21.4) is one iterated average
   against the numbers of `cancelSeq`**, so it is the test at order zero
   (`tupleInt_zero_eq`), its window average at order one
   (`tupleInt_one_eq`) and **zero beyond** (`tupleInt_two_le`).
8. `pair_power_eval` (with `xx_pow`, `xxy_pow`, `xxyy_pow`) — the residue
   pairing against a monomial of the power basis, every derivative read
   off at the origin, so `coeffTest a g f M N` vanishes once `M` or `N`
   exceeds two.

## What is left for `MixedCoefficients`

**(a) Assembly.**  Starting from `mixed_exact`, split the inner sum with
`pair_inner_split`, send the overlap part to zero with `overlap_tendsto`
and the correction with `corr_pairs_tendsto`, kill the non-pure pairs'
main part with `pair_main_cross_zero` and their configuration-form
counterpart with `nonpure_config_tendsto`, factor the pure pairs'
main part with `pair_main_value`/`main_pairs_reindex`/`pair_main_factored`
(their supports are disjoint by `supports_disjoint`, so the shifts add),
and recognise the result as the left side of `config_sum_split`.  Then
`config_limit` gives the limit
`∑_{s≤M} ∑_{t≤N} C(M,s) C(N,t) ∫₀^a tupleInt a s (tupleInt a t g) ·
tupleInt a (M-s) (tupleInt a (N-t) f)`.

**(b) Identification with `coeffTest`.**  Apply `tupleInt_zero_eq`,
`tupleInt_one_eq` and `tupleInt_two_le` twice to each factor: a term
survives only when `s,t ≤ 1` and `M-s, N-t ≤ 1`, so the double sum has at
most four terms and vanishes identically for `M ≥ 3` or `N ≥ 3`.  On the
window, `shiftPow a 0 F x = Rank.J a F x` for `x ≥ 0` whenever `F`
vanishes past `a` (both are `∫` over the same set once the tail is zero —
this small lemma still has to be written), so the surviving terms are
built from `g, J a g, J a (J a g)` and the same for `f`.  Compare with
`coeffTest a g f M N = ∫₀^a (rankB a g f x).pair (power M N)` using
`Residue.pairing` (`(product u h j v l k).pair H = matchTerms H u h j v l k`)
and `pair_power_eval`, case by case for `M, N ∈ {0,1,2}`; the overall sign
is the `(-1)^(M+N)` of `mixed_exact`.  The pattern to imitate is
`source_value` in `QuadraticTwists/SimpleZeroPrimeSum.lean` (the
single-index identification).

**(c) `MixedTrace`.**  Untouched.  The template is `FirstTrace`'s
discharge: `first_all` in `QuadraticTwists/SimpleZeroResults.lean`, which
applies `RankFirst.first_bound`.

**(d) Then** update `docs/Claims.md` (21.1 Conditional → Relative, 21.2
from Partial), `docs/Status.md`, and run the final audit.

## Working rules that matter

* `bash check.sh --record` (no executable bit) with
  `export PATH="$HOME/.elan/bin:$PATH"`; `tools/index.py` **before** it,
  `tools/coverage.py` **after** it; never two `lake` runs at once; a build
  of `SimpleZeroMixedGate` takes about ten minutes, the audit fifteen.
* `tools/report.py` rejects any `theorem`/`lemma` not at column 0; a
  docstring may not precede `include … in` or `set_option … in`; new
  blocks go **before** the file's final `end QuadraticTwists.…`.
* Box-generic lemmas go before the
  `variable (J : ℕ → Instance) (P : Finset ℕ) {a δ M : ℝ}` block; limit
  lemmas after it, with `include E hd hm hw hq in` (add `hp` when
  `common_regular` or `shift_eval_bound` is used).  Never shadow `hm`.
* Every commit: `tools/index.py`, `check.sh --record`, `coverage.py` with
  an endpoint per new theorem, `index.py --check`, a dated
  `verification/*.lean` plus its log, regenerated and verified
  `SHA256SUMS`.

## Correction published earlier

Commit `3d8de36` records that the claim "the pairs of tuples sharing a
place vanish in the limit" is **false** as stated for `side_eq_tuple`
(the concatenation keeps only one inverse factor at the shared prime).
`side_eq_tuple` is an identity; the double grouping and the gated index
object replace it.  No Lean statement was weakened.
