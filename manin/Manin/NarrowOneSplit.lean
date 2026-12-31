import Manin.PrimeFibers

/-! Degree-one prime fibers. Adapted from DegreeOneSplit and SplitNorm at
c7a6a58, with a separate name for integration with the §6 development. -/

namespace Manin

open IsDedekindDomain
open scoped NumberField

/-- There is precisely one prime above every rational prime, including those
removed by the finite set of exceptional places. -/
theorem narrowOne_split (K : Type*) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 1) {p : ℕ} (hp : p.Prime) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 1 := by
  classical
  let I := Ideal.span {(p : ℤ)}
  have hn : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hI : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hn
  haveI : I.IsMaximal :=
    ((Ideal.span_singleton_prime hn).mpr (Nat.prime_iff_prime_int.mp hp)).isMaximal hI
  have hu := primesOver_encard_le_finrank K hI
  rw [← coe_primesOverFinset hI (𝓞 K), Set.encard_coe_eq_coe_finsetCard, Nat.cast_le, hd] at hu
  obtain ⟨P, hP, hl⟩ := Ideal.exists_ideal_liesOver_maximal_of_isIntegral I (𝓞 K)
  have hm : P ∈ I.primesOver (𝓞 K) := ⟨hP.isPrime, hl⟩
  rw [← coe_primesOverFinset hI (𝓞 K), Finset.mem_coe] at hm
  change (I.primesOver (𝓞 K)).ncard = _
  rw [← coe_primesOverFinset hI (𝓞 K), Set.ncard_coe_Finset]
  exact le_antisymm hu (Finset.card_pos.mpr ⟨P, hm⟩)

end Manin
