import Manin.BiquadKernel
import Manin.TorusBrauer

/-! Example 9.3. The two rows of the table from the local kernels.
Relate the nontrivial character to the proper Brauer set on the whole
compactification via the extension from the dense open orbit. -/
namespace Manin
open Set

variable {I B E G X : Type*} [AddCommGroup B] [AddCommGroup E]
    {C : I → AddSubgroup BiquadFour} {p : B →+ E}

theorem biquad_table (hp : Function.Surjective p)
    (hB : B ≃ Quotient biquadClasses)
    (hloc : p.ker ≃ biquadLocalKernel C) :
    Nat.card B = 2 ∧
    ((∃ i, C i = ⊤) → Nat.card p.ker = 1 ∧ Nat.card E = 2) ∧
    ((∀ i, C i ≠ ⊤) → Nat.card p.ker = 2 ∧ Nat.card E = 1) := by
  have hβ := (Nat.card_congr hB).trans biquad_classes_two
  obtain ⟨s,hs⟩ := hp.hasRightInverse
  have ht := Nat.card_congr (torusFiberEquiv p s hs)
  rw [Nat.card_prod,hβ] at ht
  refine ⟨hβ,?_,?_⟩
  · intro h
    have hk : Nat.card p.ker = 1 := by
      rw [Nat.card_congr hloc,biquad_kernel_of_full C h]
      exact Nat.card_unique
    rw [hk,mul_one] at ht
    exact ⟨hk,ht.symm⟩
  · intro h
    have hk : Nat.card p.ker = 2 := by
      rw [Nat.card_congr hloc,biquad_kernel_of_proper C h,Nat.card_congr (Equiv.Set.univ _)]
      exact biquad_classes_two
    rw [hk] at ht
    exact ⟨hk,by omega⟩

variable [TopologicalSpace X] {ι : G → X} {ev : B → X → ℂ} {val : E → G → ℂ}
    (hp : Function.Surjective p) (hd : DenseRange ι) (hc : ∀ b, IsLocallyConstant (ev b))
    (he : ∀ b g, ev b (ι g) = val (p b) g) (h0 : ∀ x, ev 0 x = 1)

include hp hd hc he h0

theorem biquad_brauer_all (h : Nat.card E = 1) : brauerSet ev = univ := by
  obtain ⟨e,_,_,hbe⟩ := torus_brauer_extension hp hd hc he
  letI : Subsingleton E := (Nat.card_eq_one_iff_unique.mp h).1
  refine eq_univ_of_forall fun x b => ?_
  rw [← hbe b,Subsingleton.elim (p b) (p 0),hbe,h0]

theorem biquad_brauer_proper (h : Nat.card E = 2) (hinj : Function.Injective val) :
    ∃ χ : E, χ ≠ 0 ∧ ∃ F : X → ℂ, IsLocallyConstant F ∧
      (∀ g, F (ι g) = val χ g) ∧ brauerSet ev = {x | F x = 1} ∧ brauerSet ev ≠ univ := by
  obtain ⟨e,hl,hi,hbe⟩ := torus_brauer_extension hp hd hc he
  obtain ⟨χ,hχ,hu⟩ := (Nat.card_eq_two_iff' (0 : E)).mp h
  have hz (x) : e 0 x = 1 := by rw [← map_zero p,hbe,h0]
  have hset : brauerSet ev = {x | e χ x = 1} := by
    ext x
    constructor
    · intro hx
      obtain ⟨b,rfl⟩ := hp χ
      rw [hbe]
      exact hx b
    · intro hx b
      rw [← hbe]
      by_cases hb : p b = 0
      · rw [hb,hz]
      · rw [hu _ hb]
        exact hx
  refine ⟨χ,hχ,e χ,hl χ,hi χ,hset,?_⟩
  intro hall
  apply hχ
  apply hinj
  funext g
  rw [← hi,← hi,hz]
  change ι g ∈ {x | e χ x = 1}
  rw [← hset,hall]
  exact mem_univ _

end Manin
