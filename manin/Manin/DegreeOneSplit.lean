import Manin.SplitNorm

/-! §6. Every rational prime splits completely in a degree-one field. -/

namespace Manin
open IsDedekindDomain
open scoped NumberField

theorem degree_one_split (E : Type*) [Field E] [NumberField E]
    (hd : Module.finrank ℚ E = 1) {p : ℕ} (hp : p.Prime) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 E)).ncard = Module.finrank ℚ E := by
  classical
  let I := Ideal.span {(p : ℤ)}
  have hI : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hp.ne_zero)
  haveI : I.IsMaximal := rational_span_maximal hp
  have hu := primesOver_encard_le_finrank E hI
  rw [← coe_primesOverFinset hI (𝓞 E), Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at hu
  obtain ⟨P, hP, hl⟩ := Ideal.exists_ideal_liesOver_maximal_of_isIntegral I (𝓞 E)
  have hm : P ∈ I.primesOver (𝓞 E) := ⟨hP.isPrime, hl⟩
  rw [← coe_primesOverFinset hI (𝓞 E), Finset.mem_coe] at hm
  change (I.primesOver (𝓞 E)).ncard = _
  rw [← coe_primesOverFinset hI (𝓞 E), Set.ncard_coe_Finset]
  exact le_antisymm hu (hd.symm ▸ (Finset.card_pos.mpr ⟨P, hm⟩ : 1 ≤ _))

end Manin
