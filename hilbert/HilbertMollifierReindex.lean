import HilbertIdealMollifier

/-! §28, v1 lines 6494–6505 and 6531–6542. Recover z on the enlarged
divisor cube by summing over actual eligible ideals I = d b. The quotient
b has prime mask rest d (bits I), by sf_rest. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset QuadraticTwists.Squarefree
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X : ℝ}

theorem sf_dvd_mask (d a : Divisor (Places S X)) :
    sf d ∣ sf a ↔ submask d a := by
  constructor
  · intro h q hq
    exact (sf_dvd q a).mp (dvd_trans ((sf_dvd q d).mpr hq) h)
  · intro h
    exact ⟨sf (rest d a), (sf_rest h).symm⟩

theorem ideal_inversion (w : Divisor (Places S X) → ℝ)
    (hw : ∀ d, X < index normP d → w d = 0) (d : Divisor (Places S X)) :
    (∑ I ∈ (eligible S X).filter (fun I => sf d ∣ I),
      divisors (rest d (bits I)) / index normP (rest d (bits I)) *
        xValue normP w (bits I)) = zValue normP w d := by
  have hp (q : Places S X) : 1 < normP q := one_lt_two.trans_le (normP_lower q)
  have hz : (∏ q, zz (normP q) (d q)) = mob d * index normP d / phi normP d := by
    unfold mob index phi
    rw [← prod_mul_distrib, ← prod_div_distrib]
    exact prod_congr rfl fun q _ => by cases h : d q <;> simp [zz, h]
  unfold zValue
  rw [← hz, ← Squarefree.inversion normP hp w d]
  unfold eligible applyTo
  rw [sum_filter, sum_image (fun _ _ _ _ h => sf_injective h), sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : index normP a ≤ X
  · rw [if_pos ha, bits_sf, ← coeff_mobius hp, sf_dvd_mask]
    by_cases h : submask d a
    · rw [if_pos h]
      congr 1
      unfold divisors index tensor
      rw [← prod_div_distrib]
      refine prod_congr rfl fun q _ => ?_
      have hh := h q
      cases hd : d q <;> cases he : a q <;> simp [hd, he, rest, V] at hh ⊢
    rw [if_neg h]
    unfold submask at h
    push_neg at h
    obtain ⟨q,hq,haq⟩ := h
    unfold tensor
    rw [prod_eq_zero (mem_univ q) (by simp [hq,haq,V]), zero_mul]
  rw [if_neg ha, coeff_zero hp hw a (lt_of_not_ge ha), mul_zero]

theorem ideal_first_sum (w : Divisor (Places S X) → ℝ)
    (hw : ∀ d, X < index normP d → w d = 0) :
    (∑ I ∈ eligible S X, xValue normP w (bits I) / (Ideal.absNorm I : ℝ)) =
      Squarefree.H normP w := by
  have hp (q : Places S X) : 1 < normP q := one_lt_two.trans_le (normP_lower q)
  unfold eligible
  rw [sum_image (fun _ _ _ _ h => sf_injective h), sum_filter, ← Squarefree.first normP hp w]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : index normP a ≤ X
  · rw [if_pos ha, bits_sf, ← coeff_mobius hp, sf_norm]
  rw [if_neg ha, coeff_zero hp hw a (lt_of_not_ge ha), zero_div]

end QuadraticTwists.Hilbert.Hecke
