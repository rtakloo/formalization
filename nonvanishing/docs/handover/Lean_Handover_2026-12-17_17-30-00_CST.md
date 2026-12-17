# Lean handover, 17 December 2026, 17:30 CST

Successor to `Lean_Handover_2026-12-17_15-00-00_CST.md`. Everything below
was verified; nothing is anticipated. Commits since that handover:
`2e715c9`, `b10dca0`, and the one carrying this file.

## Scope

§§22-30, the Hilbert modular sections, are outside the scope of this
formalization (the author's decision of 17 December 2026). **Section 21
is the last section in scope.** The task is to discharge
`FirstCoefficients` at orders two and above, then `MixedCoefficients` and
`MixedTrace` for (21.5), which turns Theorem 21.1 from Conditional to
Relative and Proposition 21.2 from Partial.

## What changed: the analysis for orders ≥ 2 is finished

The obstacle the 15:00 handover named is gone, and so is every analytic
step that depended on it.

- `antideriv_smooth`, `shiftPow_zero`, `shiftPow_succ`,
  `shiftPow_smooth`: the shift integral `∫₀ᵃ t^m F(x+t) dt` is smooth on
  smooth F. One integration by parts drops the weight and replaces F by
  an antiderivative, so induction on m closes it. Nothing is
  differentiated under an integral sign anywhere.
- `nestedPrime`, `nestedInt`, `nestedInt_smooth`, `prime_weight_bound`,
  `nested_prime_limit`, `nested_prime_tendsto`: the nested prime sums
  indexed by a list of multiplicities converge to the iterated shift
  integrals, uniformly on every bounded range of the accumulated shift.
- `nestedPrime_abs_le`, `nestedPrime_defect_le`: a nested sum is bounded
  by the product of its levels' weights; with one extra `1/(p-1)` at the
  outer level the prefactor is `share_pow_tendsto`'s, which vanishes. So
  tuples of places with a repeat contribute nothing in the limit.

## What is left: assembly, and it is the bulk of the work

`moment_grouped` gives, exactly and for every n, a sum over **subsets**
S of the places of
`(−1)^{|S|}·∏_{p ∈ S} 1/(p−1)·surjSum(S,n)·(common evaluation at the
shift Σ_{p ∈ S} l_p − correction)`. `nested_prime_limit` gives the limit
of sums over **ordered tuples** of places with fixed multiplicities. The
work is to connect the two.

1. **The subset-to-tuple bridge.** A subset of size s corresponds to s!
   injective tuples `Fin s → Place`, and injective tuples differ from all
   tuples by the repeats already shown negligible. The pieces for the
   factorial: `Finset.orderIsoOfFin (h : S.card = k) : Fin k ≃o S` and
   `Fintype.card_perm`; the fibre of `t ↦ image t univ` over an S of card
   s, restricted to injective t, is in bijection with `Equiv.Perm (Fin s)`
   by composing with a fixed enumeration of S. Then
   `Finset.sum_fiberwise_of_maps_to` and `Finset.sum_const` give
   `∑_{t injective} g(image t) = ∑_{|S| = s} s!·g(S)`.
2. **The multinomial expansion of `surjSum`.** For |S| = s with an
   enumeration, `surjSum(S,n)` is the sum over compositions
   `(c_1,…,c_s)` of n into s positive parts of `(n!/∏ c_r!)·∏_r l^{c_r}`:
   classify the surjections by their fibre sizes. This is what turns each
   group into a `nestedPrime` with list `[c_1−1,…,c_s−1]`.
3. **Discard the correction** with `corr_set_le` and
   `share_pow_tendsto`.
4. **The combinatorial cancellation** that makes the total vanish for
   n ≥ 2, verified by hand at n = 2 in `docs/proofs/RankCoefficients.md`.

**A route not to take.** Möbius inversion over the subset lattice, to
write `surjSum` in terms of the powers `(Σ_{p ∈ R} l_p)^n`, does not
help: in `moment_grouped` the shift and the weight depend on S while the
inverted power would depend on R ⊆ S, so the term does not factor.
`subset_pow` is still worth keeping as the forward identity, but step 2
above, not inversion, is the route. Mathlib's
`Mathlib/Combinatorics/Enumerative/InclusionExclusion.lean` is about
biUnions of sets and does not provide the lattice inversion.

**Scale.** Steps 1 and 2 are each a standard but fiddly formalization,
on the order of a hundred lines apiece with several build cycles; step 4
needs the general alternating identity behind the n = 2 check. Then
(21.5) is untouched beyond its statements: `MixedTrace`'s analogue
`FirstTrace` was discharged by `RankFirst.first_bound`, which is the
template. Several working sessions, not one.

Do **not** expect orders ≥ 2 to vanish termwise. They do not: repeated
places are not suppressed, and an earlier handover's guess that a
termwise bound would do was wrong (corrected in `5041ca5`).

## Traps

Those in the 08:45 and 15:00 handovers still apply. New today:

1. `intervalIntegral.integral_comp_add_left` must be given the bare
   function; an eta-expanded `(fun u => F u)` leaves a beta-redex and the
   rewrite will not match.
2. `le_trans (sum_le_sum …) …` cannot infer the intermediate sum. Pin it
   with an explicit `have` for the termwise bound, then
   `(sum_le_sum h).trans`.
3. `div_le_div_iff` is deprecated; use `div_le_div_iff₀`.
4. `List.mem_cons_self` takes no explicit arguments in this Mathlib.
5. `positivity` cannot see `0 < C.p j - 1`; supply
   `one_div_nonneg.mpr (place_sub_pos C j).le` by hand.
6. `tools/coverage.py` rejects `def`s, `antideriv` included. Only
   theorems may be listed as dependencies.
7. An "automatically included section variable(s) unused" warning on a
   theorem that plainly uses them is an artifact of a failed elaboration
   elsewhere in the same declaration; fix the real error and it goes.

## Before each commit

`tools/index.py`; `check.sh --record`; `tools/coverage.py` with checks
added for the new endpoints; `tools/index.py --check`; a dated
`verification/*.lean` with its log, checked for the axiom union; then
regenerate `SHA256SUMS` from `git ls-files` excluding itself (BSD `xargs`
has no `-a`: use `xargs … < file`) and run `shasum -a 256 -c SHA256SUMS`.
Never claim verification Lean did not give.
