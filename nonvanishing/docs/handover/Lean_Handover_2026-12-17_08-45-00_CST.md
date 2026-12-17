# Lean handover, 17 December 2026, 08:45 CST

Successor to `Lean_Handover_2026-12-16_23-40-00_CST.md`, whose addenda
this document replaces. Everything below was verified; nothing is
anticipated. Commits `716ed09`, `61ef555`, `778311b`, `130d814`,
`1bfc385`, `03f2267`, `3d77aad`, all on `main`.

Audit at `3d77aad`: 4594 indexed public theorems, 7982 declarations,
transitive axiom union `{propext, Classical.choice, Quot.sound}`,
`check.sh --record` exit 0, no `sorry`, `SHA256SUMS` 980 OK. The only new
trust assumption in the project remains `Exceptions.Ratio.Hadamard`.

## Where §21.1 stands

The target is `SimpleZeroBridge.FirstCoefficients δ`: for every prime set
P, every `a ∈ (0, Residue.length δ)`, every test `g` and **every order
m**, `singleMoment (boxAt (J k) P a) (extension a g) m` converges to
`DiffTrace.sourceTest a g m`, which is `∫₀ᵃ g` at m = 0, `−∫₀ᵃ J a g` at
m = 1, and `0` at every m ≥ 2.

Order one is proved (`first_coefficient_one`, commit `5ed90f0`); order
zero is `first_coefficient_zero`. For general m the exact coefficient is
now available in a form ready for the limit.

### The chain, all in `QuadraticTwists/SimpleZeroPrimeSum.lean`

1. `moment_tuples`: `singleMoment` is by definition a sum of
   `coordLog (ix d)^n`, which splits over tuples `t : Fin n → B.Place`.
   No derivative is taken anywhere in this route.
2. `moment_separable`: the squarefree transform factorizes place by
   place, giving `localFactor`.
3. `localFactor_out`, `localFactor_in`, `localFactor_prod`,
   `moment_exact`: the exact n-th coefficient.
4. `gate_prod`: the local factors gate the divisor sum — zero unless
   every place of `support B t` divides the index, and there they
   contribute the prime factor.
5. `flipSet`, `sum_flipSet`, `prod_flipSet`, `index_flipSet`,
   `weight_flipSet`, `log_index_flipSet`, `drop_flipSet`,
   `profile_flipSet`, `cut_flipSet_profile`: the multi-prime insertion.
   The cutoff discrepancy is removed **exactly**, not estimated: where
   the cutoff changes under the insertion the shifted argument exceeds
   `a` and `Rank.Test` makes `g` vanish there. This is a deviation from
   the manuscript in the agent's favour; the manuscript estimates it.
6. `inner_shiftedSet`: the assembled inner identity, the analogue of
   `inner_shifted` for a whole support.
7. `corrSet`, `inner_div_set`, `corr_set_le`, `mass_meets_set`: the
   correction from the indices meeting the support, with the union bound
   it needs (the summands have no sign).
8. `moment_shifted`: for every n,
   `A_n = Σ_t (prime factor of S(t)) · (common evaluation at the argument
   shifted by Σ_{p ∈ S(t)} l_p − correction)`, exactly.
9. `primeFactor_eq`, `prod_mult_pow`, `mult_sum`: the prime factor as a
   sign `(−1)^{|S|}`, the product of the coordinates along the tuple, and
   one `1/(p−1)` for each **distinct** place.

### Analytic input, already proved

- `prime_power_limit`: `Σ_p l_p^{m+1}/(p−1)·f(l_p) → ∫₀ᵃ t^m f` for every
  m and every smooth f. No new regular family is needed: these are the
  measure of `primeAtoms` tested against `x^m f x`, so
  `Atoms.Regular.fixed` gives the limit.
- `share_pow_tendsto`: `Σ_p l_p^n/(p−1)·1/(p−1) → 0` for every n ≥ 1. The
  case n = 1 is `share_tendsto`; the rest follows from `coordLog_le`,
  every place of the box sitting below the cutoff so that `l_p ≤ a`.
- `nested_limit`, `corr_tendsto`, `inner_uniform`, `shift_integral`: the
  order-one assembly, reusable.

## What is left, in order

1. **Group the tuple sum by the induced partition of `Fin n`.** Each
   group has a fixed support size `s` and fixed multiplicities
   `(c_1, …, c_s)` with `Σ c_i = n` (`mult_sum`), and contains
   `n!/∏ c_i!` tuples per injective choice of `s` distinct places. The
   natural Lean route is to sum over `s`, over injections
   `Fin s ↪ B.Place`, and over compositions of n into s positive parts,
   with a bijection onto the tuples; `Finset.prod_fiberwise_of_maps_to`
   and `mult` are the tools already in place.
2. **Discard the correction on each group**, with `corr_set_le` and
   `share_pow_tendsto`. The extra `1/(p−1)` turns a prime sum with a
   positive limit into one that vanishes; this is why `corr_set_le`'s
   bound, a constant for fixed S, is enough after summing over tuples.
3. **Limit of the main term on each group**: `prime_power_limit` in each
   of the `s` prime variables, and `nested_limit` for the common
   evaluation at the shifted argument, giving an iterated integral of
   `Rank.J a g` over the `s`-fold shift.
4. **The combinatorial cancellation.** At n = 2 it is checked by hand in
   `docs/proofs/RankCoefficients.md`: the diagonal tuples give
   `−∫₀ᵃ t·J a g(t) dt`, the off-diagonal ones
   `+∫₀ᵃ∫₀ᵃ J a g(t+u) dt du = ∫₀ᵃ J²g`, and one integration by parts
   against `(J²g)′ = −J a g` cancels them exactly. The general statement
   is that the alternating sum over partitions vanishes for n ≥ 2.

Do **not** expect the orders ≥ 2 to vanish termwise. They do not: the
repeated places are not suppressed, and an earlier handover's guess that
a termwise bound would do was wrong (corrected in `5041ca5`).

After §21.1: `MixedCoefficients` and `MixedTrace` for (21.5), both
untouched, and then §§22–30.

## Traps, in addition to those in the 16 December handover

1. An inline type-ascribed `prod_congr rfl (fun j hj => by …) : <type>`
   inside `rw [...]` does not elaborate; state each such step as its own
   `have` with the full type written out.
2. `inner_shiftedSet` and `moment_shifted` need
   `set_option maxHeartbeats 1600000 in`. The statements are large and
   the sums run over a function type.
3. To rewrite a general-`B` lemma into a `boxAt I P a` goal, first
   `simp only [boxAt_J]` so that `T (boxAt I P a).J` becomes `T I`, and
   pull the auxiliary facts through `rw [boxAt_J] at h`. `rw` will not
   match across the projection on its own, because `boxAt` is a plain
   `def`.
4. `pow_le_pow_left` is deprecated; use `pow_le_pow_left₀`.
5. `tools/coverage.py` reads the recorded dependency report, so
   `check.sh --record` must run before it, and a dependency outside the
   namespace is still written with the namespace prefix, e.g.
   `rankprofile + "Atoms.Regular.fixed"`.
6. `tools/coverage.py` rejects `def`s; list only theorems.
7. `field_simp` can leave a postponed side goal no later tactic can
   reach. Where that happened (`localFactor_out`) the fix was
   `linear_combination (-(B.p j - 1)⁻¹) * hpp` with
   `hpp : B.p j * (B.p j)⁻¹ = 1`.

## Before each commit

`tools/index.py`; `check.sh --record`; `tools/coverage.py` with checks
added for the new endpoints; `tools/index.py --check`; a dated
`verification/*.lean` with its log, checked for the axiom union; then
regenerate `SHA256SUMS` from `git ls-files` excluding itself (BSD `xargs`
has no `-a`: use `xargs … < file`) and run `shasum -a 256 -c SHA256SUMS`.
Never claim verification Lean did not give.
