import Manin.NarrowFinite

/-! §19. Exact division in a narrow ray class. The interval enters as
a set, so its original endpoint conventions are unchanged by division. -/

namespace Manin

open scoped Classical NumberField nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

noncomputable def unitaryRayBox (q : (Ideal (𝓞 K))⁰) (c : NarrowClass q) (I : Set ℝ) (X : ℝ) :
    Finset (PrimeToIdeal q) :=
  (normWindow q (2 * X)).filter fun J => narrowClass J = c ∧ idealNorm J / X ∈ I

/-- For the intervals of Lemma 19.1, the auxiliary cutoff removes no ideals. -/
theorem unitary_mem_ray_box {c : NarrowClass q} {I : Set ℝ} {X : ℝ}
    (hI : I ⊆ Set.Icc 1 2) (hX : 0 < X) {J : PrimeToIdeal q} :
    J ∈ unitaryRayBox q c I X ↔ narrowClass J = c ∧ idealNorm J / X ∈ I := by
  rw [unitaryRayBox, Finset.mem_filter, mem_normWindow]
  exact ⟨And.right, fun h => ⟨(div_le_iff₀ hX).mp (hI h.2).2, h⟩⟩

noncomputable def unitaryRayMultiply (D : PrimeToIdeal q) : PrimeToIdeal q ↪ PrimeToIdeal q :=
  ⟨narrowMul D, fun _ _ h => Subtype.ext (mul_left_cancel₀ D.property.1
    (congrArg Subtype.val h))⟩

theorem unitary_ray_multiply_mem (D J : PrimeToIdeal q) (c : NarrowClass q) (I : Set ℝ) (X : ℝ) :
    narrowMul D J ∈ unitaryRayBox q c I X ↔
      J ∈ unitaryRayBox q ((narrowClass D)⁻¹ * c) I (X / idealNorm D) := by
  have hp : 0 < idealNorm D := zero_lt_one.trans_le (one_le_idealNorm D)
  have hnorm : idealNorm (narrowMul D J) = idealNorm D * idealNorm J :=
    idealNorm_multiplicative.2 D J _ rfl
  have hclass : narrowClass (narrowMul D J) = narrowClass D * narrowClass J :=
    narrowClass_multiplicative.2 D J _ rfl
  simp only [unitaryRayBox, Finset.mem_filter, mem_normWindow, hnorm, hclass,
    eq_inv_mul_iff_mul_eq, div_div_eq_mul_div, mul_comm (idealNorm D) (idealNorm J)]
  rw [← mul_div_assoc, le_div_iff₀ hp]

/-- The embedding realizes a bijection from the translated, rescaled
box onto the multiples. The divisor need not be squarefree. -/
theorem unitary_ray_division (D : PrimeToIdeal q) (c : NarrowClass q) (I : Set ℝ) (X : ℝ) :
    (unitaryRayBox q c I X).filter (fun J => D.val ∣ J.val) =
      (unitaryRayBox q ((narrowClass D)⁻¹ * c) I (X / idealNorm D)).map
        (unitaryRayMultiply D) := by
  ext J
  rw [Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨hj, L, hL⟩
    have hn : L ≠ 0 := by
      rintro rfl
      exact J.property.1 (hL.trans (mul_zero _))
    have hc : IsCoprime L q.val :=
      J.property.2.of_isCoprime_of_dvd_left (hL.symm ▸ dvd_mul_left L D.val)
    let B : PrimeToIdeal q := ⟨L, hn, hc⟩
    have he : narrowMul D B = J := Subtype.ext hL.symm
    exact ⟨B, (unitary_ray_multiply_mem D B c I X).mp (he.symm ▸ hj), he⟩
  · rintro ⟨B, hb, rfl⟩
    exact ⟨(unitary_ray_multiply_mem D B c I X).mpr hb, dvd_mul_right _ _⟩

theorem unitary_ray_division_card (D : PrimeToIdeal q) (c : NarrowClass q) (I : Set ℝ) (X : ℝ) :
    ((unitaryRayBox q c I X).filter (fun J => D.val ∣ J.val)).card =
      (unitaryRayBox q ((narrowClass D)⁻¹ * c) I (X / idealNorm D)).card := by
  rw [unitary_ray_division, Finset.card_map]

end Manin
