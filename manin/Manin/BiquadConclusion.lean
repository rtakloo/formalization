import Manin.BiquadDuality

/-! Example 9.3. Combine the two local calculations with the
evaluation diagram, duality and the extension of characters. -/
namespace Manin
open Set
open scoped Classical

variable {B C D L M E : Type*} [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [AddCommGroup L] [AddCommGroup M] [AddCommGroup E]
    {S P : Type*} [MulAction (Multiplicative BiquadFour) S] [AddCommGroup P]
    [NoZeroSMulDivisors ℤ P] (A : BiquadSequence S P)
    (j : B →+ C) (r : C →+ D) (e : C →+ L) (t : D →+ M) (u : L →+ M)
    (hjr : ∀ b, r (j b) = 0) (hs : ∀ c, t (r c) = u (e c))
    (ht : Function.Injective t)
    {m n : ℕ} (w : C ≃ Quotient (biquadGaloisClasses (biquadRational m n)))
    (hr : ∀ c, r c = 0 ↔ w c ∈ biquadGaloisKernel (biquadRational m n) A)
    (he : ∀ c, e c = 0 ↔ ∀ i,
      biquadRestriction (biquadRational m n) (biquadPlaceRestriction i)
        (biquad_place_continuous i) (w c) =
      Quotient.mk (biquadGaloisClasses ((biquadRational m n).comp (biquadPlaceRestriction i)))
        (biquadZeroTwo ((biquadRational m n).comp (biquadPlaceRestriction i))))

variable [Fintype B] (hj : Function.Injective j)
    (hβ : Nat.card B = Nat.card (Quotient (biquadContinuousClasses A (biquadRational m n))))
    (a : u.ker ≃+ E)
    (hlift : ∀ (x : L) (k : ℕ), 0 < k → k • x = 0 → ∃ c, e c = x)
    (hkill : ∃ k : ℕ, 0 < k ∧ ∀ x : u.ker, k • x.val = 0)

variable {T X G : Type*} [AddCommGroup T] [Fintype T] [TopologicalSpace X]
    (pair : e.ker ≃ AddChar T ℂ)
    {ι : G → X} {ev : B → X → ℂ} {val : E → G → ℂ}
    (hd : DenseRange ι) (hc : ∀ b, IsLocallyConstant (ev b))
    (hev : ∀ b g, ev b (ι g) = val (torusEvaluation j r e t u hjr hs a b) g)
    (h0 : ∀ x, ev 0 x = 1)

include hj ht hr he hβ hlift hkill pair hd hc hev h0 in
theorem biquad_conclusion (hm : m.Prime) (hn : n.Prime) (hmn : m ≠ n) :
    Nat.card B = 2 ∧ Nat.card T * Nat.card E = Nat.card B ∧
    ((∃ i, biquadPlaces m n i = ⊤) → Nat.card T = 1 ∧ Nat.card E = 2 ∧
      (Function.Injective val → (∃ χ : E, χ ≠ 0 ∧ ∃ F : X → ℂ, IsLocallyConstant F ∧
        (∀ g, F (ι g) = val χ g) ∧ brauerSet ev = {x | F x = 1} ∧ brauerSet ev ≠ univ) ∧
        ∀ {Y : Type} (d : Y → X), (∀ y, d y ∈ brauerSet ev) → ¬ DenseRange d)) ∧
    ((∀ i, biquadPlaces m n i ≠ ⊤) → Nonempty (T ≃+ ZMod 2) ∧
      Nat.card T = 2 ∧ Nat.card E = 1 ∧ brauerSet ev = univ) := by
  obtain ⟨hp,hb,hk,hE⟩ := biquad_detection A j r e t u hjr hs ht w hr he hj hβ a hlift hkill hm hn hmn
  have hT := (biquad_pairing_order pair).trans
    ((biquad_evaluation_order A r e t u hs ht w hr he).trans
      (biquad_rational_rows A hm hn hmn).2.2)
  refine ⟨hb,?_,?_,?_⟩
  · rw [hT,hE,hb]
    split <;> norm_num
  · intro h
    rw [if_pos h] at hT hE
    refine ⟨hT,hE,fun hinj => ?_⟩
    have hh := biquad_brauer_proper hp hd hc hev h0 hE hinj
    refine ⟨hh,?_⟩
    obtain ⟨_,_,_,_,_,_,hproper⟩ := hh
    exact fun d => biquad_not_dense hc hproper d
  · intro h
    rw [if_neg (not_exists.mpr h)] at hT hE
    exact ⟨biquad_group_two hT,hT,hE,biquad_brauer_all hp hd hc hev h0 hE⟩

end Manin
