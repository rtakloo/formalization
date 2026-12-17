# Lean handover, 17 December 2026, 15:00 CST

Successor to `Lean_Handover_2026-12-17_08-45-00_CST.md`. Everything below
was verified; nothing is anticipated. Commits since that handover:
`3ebe30b`, `7299ab6`, both on `main`.

Audit at `7299ab6`: 4601 indexed public theorems, 7993 declarations,
transitive axiom union `{propext, Classical.choice, Quot.sound}`,
`check.sh --record` exit 0, no `sorry`, `SHA256SUMS` 985 OK. The only new
trust assumption in the project remains `Exceptions.Ratio.Hadamard`.

## Scope

The author set §§22-30, the Hilbert modular sections, outside the scope
of this formalization on 17 December 2026. **Section 21 is the last
section in scope.** Do not start work on §§22-30. `docs/Status.md`
records this; the claim register is unchanged, since its entries record
formal coverage rather than intent.

The task is to finish §21 relative to standard results: discharge
`FirstCoefficients` at orders two and above, then `MixedCoefficients` and
`MixedTrace` for (21.5), which turns Theorem 21.1 from Conditional to
Relative and Proposition 21.2 from Partial.

## The §21.1 chain, all proved

`QuadraticTwists/SimpleZeroPrimeSum.lean`, in dependency order:
`moment_tuples` → `moment_separable` → `localFactor_out`/`localFactor_in`
→ `localFactor_prod` → `moment_exact` → (with `gate_prod`, the `flipSet`
family and `cut_flipSet_profile`) `inner_shiftedSet` → (with `corrSet`,
`inner_div_set`) `moment_shifted` → `moment_grouped`.

`moment_grouped` is the current front: for every n,

> A_n = Σ over subsets S of the places of
>   (−1)^{|S|} · ∏_{p ∈ S} 1/(p−1) · surjSum(S,n) ·
>     ( common evaluation at the argument shifted by Σ_{p ∈ S} l_p
>       − correction from the indices meeting S ),

exactly, with no derivative and no estimate in its derivation.
`support_card_le` bounds |S| by n.

Available analytic input: `prime_power_limit` and its uniform form
`prime_power_uniform`, `share_pow_tendsto`, `corr_set_le`,
`regular_uniform_on`, `nested_limit`, `shift_integral`.
Combinatorial input: `subset_pow`, `primeFactor_eq`, `prod_mult_pow`,
`mult_sum`.

## What is left, in order

1. **`T_c` smoothness.** Prove that `(T_c Φ)(x) = ∫₀ᵃ t^{c−1} Φ(x+t) dt`
   is smooth whenever Φ is. Route that avoids differentiating under the
   integral sign: substitute u = x + t to get ∫_x^{x+a} (u−x)^{c−1}Φ(u)du,
   expand (u−x)^{c−1} binomially, and write the result as a finite
   combination of x^i·(Ψ_i(x+a) − Ψ_i(x)) with Ψ_i an antiderivative of
   u^{c−1−i}Φ(u); antiderivatives of continuous functions are C¹ by the
   fundamental theorem of calculus, and smoothness follows by induction
   on the order. The base case of the whole induction needs nothing new:
   at s = 1 the inner object's limit is `Rank.J a g`, smooth by
   `Rank.j_smooth` with derivative −g by `Rank.j_deriv`.
2. **The s-fold prime limit, by induction on s.** Two observations fix
   its shape, and both are already proved in Lean:
   - the sum over *distinct* places may be replaced by the sum over all
     s-tuples, because a repeated place contributes a factor
     Σ_p l_p^{c+c'}/(p−1)², which vanishes by `share_pow_tendsto`;
   - the step is `G_s(x) = Σ_j w(l_j)·G_{s−1}(x + l_j)`: replace the
     inner sum by its limit at a cost of (total prime mass)·sup|G−H|,
     then apply `prime_power_uniform` with the accumulated shift as the
     parameter. That is what `regular_uniform_on` was generalized for.
3. **Assemble the orders two and above.** Expand `surjSum` by
   inclusion-exclusion from `subset_pow`, apply step 2 for each support
   size, discard the correction with `corr_set_le` and
   `share_pow_tendsto`, and check the combinatorial cancellation. It is
   verified by hand at n = 2 in `docs/proofs/RankCoefficients.md`: the
   diagonal tuples give −∫₀ᵃ t·J a g(t) dt, the off-diagonal ones
   +∫₀ᵃ J²g, and one integration by parts against (J²g)′ = −J a g
   cancels them exactly.
4. **Discharge `FirstCoefficients`** in `SimpleZeroBridge.lean`.
5. **(21.5)**: `MixedCoefficients` and `MixedTrace`, both untouched.
   `MixedTrace`'s analogue `FirstTrace` was discharged by
   `RankFirst.first_bound`, which is the template.
6. Update `docs/Claims.md` (21.1 to Relative, 21.2 from Partial),
   `docs/Status.md`, `docs/proofs/*`, and audit.

Do **not** expect orders ≥ 2 to vanish termwise. They do not: repeated
places are not suppressed, and an earlier handover's guess that a
termwise bound would do was wrong (corrected in `5041ca5`).

## Traps

Those in the 08:45 handover still apply, in particular
`set_option maxHeartbeats 1600000 in` for the large statements,
`simp only [boxAt_J]` before rewriting a general-`B` lemma into a
`boxAt` goal, and `tools/coverage.py` needing `check.sh --record` first.
Two more:

1. `Finset.card_ne_zero_iff_nonempty` does not exist; it is
   `Finset.card_ne_zero`.
2. This repository has no git identity of its own, and the earlier
   commits relied on auto-detection from the hostname, which changed.
   `user.name` and `user.email` are now set in `.git/config` to the
   identity the whole history carries,
   `Ramin Takloo-Bighash <ramintakloo-bighash@Ramins-MacBook-Pro-4.local>`.
   That address is a machine-local hostname, so GitHub will not link
   these commits to the author's account.

## Before each commit

`tools/index.py`; `check.sh --record`; `tools/coverage.py` with checks
added for the new endpoints; `tools/index.py --check`; a dated
`verification/*.lean` with its log, checked for the axiom union; then
regenerate `SHA256SUMS` from `git ls-files` excluding itself (BSD `xargs`
has no `-a`: use `xargs … < file`) and run `shasum -a 256 -c SHA256SUMS`.
Never claim verification Lean did not give.
