# Lean handover, 17 December 2026, 18:10 CST

Successor to `Lean_Handover_2026-12-17_17-30-00_CST.md`. Everything below
was verified; nothing is anticipated. Commits since that handover:
`9be1fcf`, `f11f1bb`, `7c9311f`, `6884283`, and the one carrying this
file.

## Scope

§§22-30, the Hilbert modular sections, are outside the scope of this
formalization (the author's decision of 17 December 2026). **Section 21
is the last section in scope.** The task is to discharge
`FirstCoefficients` at orders two and above, then `MixedCoefficients` and
`MixedTrace` for (21.5), which turns Theorem 21.1 from Conditional to
Relative and Proposition 21.2 from Partial.

## What changed: three of the four assembly steps are done

The 17:30 handover listed four steps between `moment_grouped` and
`FirstCoefficients`. Three are now proved, and the dead end it warned
about was indeed avoided.

- `subset_sum_unique`, `multinomial_restrict`, `prod_restrict`,
  `multiTerm`, `multiTerm_sum`, `surjSum_multinomial` (`9be1fcf`): the
  sum over the tuples with support exactly S is the sum over the
  compositions of n into positive parts indexed by S, each weighted by
  its multinomial coefficient. Mathlib's
  `Finset.sum_pow_eq_sum_piAntidiag` expands the power over all
  compositions supported anywhere in S; splitting by the exact support
  gives Σ_{R ⊆ S} multiTerm(R,n), while `subset_pow` gives
  Σ_{R ⊆ S} surjSum(R,n); `subset_sum_unique`, by strong induction on
  the subset, identifies the terms.
- `card_injective_fiber`, `sum_injective_image` (`f11f1bb`): a symmetric
  sum over the subsets of size s is the sum over the injective tuples
  divided by s!. The injective tuples over S are the increasing
  enumeration `Finset.orderEmbOfFin` composed with a permutation of
  `Fin s`; `Finset.range_orderEmbOfFin` gives the surjectivity and
  `Equiv.ofBijective` the permutation.
- `extend`, `extend_apply`, `extend_zero`, `multinomial_reindex`,
  `multiTerm_reindex` (`7c9311f`): the group over the image of an
  injective tuple, reindexed to the compositions on `Fin s` with every
  part positive. The inverse of `k ↦ k ∘ t` is the choice-free
  `extend t c j = Σ_r [t r = j] c r`.
- `consEquiv`, `sum_tuple_succ`, `nestedPrime_tuple` (`6884283`): a
  nested prime sum, indexed by a composition through `List.ofFn`, as one
  sum over tuples of places. This is the form the assembly's injective
  tuples can be compared with.

Both `multinomial_restrict` and `multinomial_reindex` are proved by
cancelling `Nat.multinomial_spec` against itself rather than by
induction, which is much shorter than it first looks.

## What is left

In `docs/proofs/RankCoefficients.md`, in order:

1. **The non-injective tuples are negligible.** A tuple with
   `t r = t r'` for some `r < r'` contributes a sum that factorises: the
   levels away from r and r' give their total weights, bounded by
   `nestedPrime_abs_le`, and the two merged levels give
   Σ_p l_p^{c_r + c_r' + 2}/(p−1)², which `share_pow_tendsto` sends to
   zero. In tuple form this needs the factorisation of a *constrained*
   product-sum over `Fin s` — the sum over `{t | t r = t r'}` of
   `∏_q w_q (t q)`. That factorisation is the piece not yet written and
   is the next thing to do; `nestedPrime_defect_le` is the shape of the
   conclusion.
2. **Assemble the chain**: `moment_grouped`, then
   `surjSum_multinomial`, then `sum_injective_image` over each size,
   then `multiTerm_reindex` on each injective tuple, then
   `nestedPrime_tuple` and `nested_prime_tendsto`, with the
   non-injective tuples discarded by step 1.
3. **Discard the correction** with `corr_set_le` and
   `share_pow_tendsto`.
4. **The combinatorial cancellation** that makes the total vanish for
   n ≥ 2, verified by hand at n = 2 in the proof note.

Then (21.5), untouched beyond its statements: `MixedCoefficients` and
`MixedTrace`. `FirstTrace`'s discharge by `RankFirst.first_bound` is the
template for the latter.

Do **not** expect orders ≥ 2 to vanish termwise. They do not: repeated
places are not suppressed, and an earlier handover's guess that a
termwise bound would do was wrong (corrected in `5041ca5`).

Do **not** try Möbius inversion over the subset lattice. The 17:30
handover explains why it cannot work here, and `9be1fcf` shows the route
that does.

## Traps

Those in the 08:45, 15:00 and 17:30 handovers still apply. New today:

1. The factorial postfix `!` is not in scope in this file; write
   `Nat.factorial`.
2. `tools/coverage.py` prefixes every dependency with `QuadraticTwists.`,
   so a Mathlib name such as `Nat.multinomial_spec` cannot be listed as a
   dependency. Only project theorems may be.
3. After `simp only [Finset.mem_filter, Finset.mem_univ, true_and,
   Finset.mem_image]` a `mem_image` goal has two components, not three:
   use `⟨σ, rfl⟩`, not `⟨σ, -, rfl⟩`.
4. `ext i` on an equality of `Equiv.Perm (Fin s)` descends through
   `Fin.ext` to the underlying naturals. Use
   `refine Equiv.ext fun i => ?_`.
5. `Finset.sum_nbij'` takes `i j hi hj left_inv right_inv h`, in that
   order; the goals it leaves carry beta-redexes such as
   `(fun c => extend B t c) c j`, which `rw` will not match. Put a
   `show` with the reduced form first.
6. Mathlib here has no `Equiv.piFinSucc`; `consEquiv` in
   `SimpleZeroPrimeSum.lean` is the local replacement.

## Before each commit

`tools/index.py`; `check.sh --record`; `tools/coverage.py` with checks
added for the new endpoints; `tools/index.py --check`; a dated
`verification/*.lean` with its log, checked for the axiom union; then
regenerate `SHA256SUMS` from `git ls-files` excluding itself (BSD `xargs`
has no `-a`: use `xargs … < file`) and run `shasum -a 256 -c SHA256SUMS`.
Never claim verification Lean did not give.
