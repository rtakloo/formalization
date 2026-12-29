import HilbertWWDivisor
import HilbertWWSeparation
import Mathlib.NumberTheory.NumberField.ProductFormula

/-! §25 WW10. Transfer the finite square roots using the field
product formula. The good prime set may grow with K. All further
places have a separate budget for the fixed exceptional factors. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real Oscillation
open scoped Classical
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem finite_roots (x : Fˣ) (T : Finset (FinitePlace F))
    (hs : ∀ w : FinitePlace F, w ∉ T → w (x:F) = 1)
    (hp : ∀ j, 0 < arch IsTotallyReal.isReal (x:F)⁻¹ j) :
    (∏ w ∈ T, √(w (x:F))) = ∏ j, √(arch IsTotallyReal.isReal (x:F)⁻¹ j) := by
  have h := FinitePlace.prod_eq_inv_abs_norm x.ne_zero
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := T)
    (fun w hw => Classical.byContradiction fun hn => hw (hs w hn))] at h
  have e := arch_norm IsTotallyReal.isReal (x:F)⁻¹
  have hinv : Algebra.norm ℚ (x:F)⁻¹ = (Algebra.norm ℚ (x:F))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul,inv_mul_cancel₀ x.ne_zero,map_one]
  simp only [fun j => abs_of_pos (hp j),hinv,abs_inv] at e
  have eq : (∏ w ∈ T, w (x:F)) = ∏ j, arch IsTotallyReal.isReal (x:F)⁻¹ j := h.trans e.symm
  have a : 0 ≤ ∏ w ∈ T, √(w (x:F)) := prod_nonneg fun _ _ => sqrt_nonneg _
  have b : 0 ≤ ∏ j, √(arch IsTotallyReal.isReal (x:F)⁻¹ j) := prod_nonneg fun _ _ => sqrt_nonneg _
  apply (sq_eq_sq₀ a b).mp
  rw [← prod_pow,← prod_pow]
  simp only [fun j => sq_sqrt (hp j).le]
  exact (prod_congr rfl (fun w _ => sq_sqrt (w.val.nonneg (x:F)))).trans eq

theorem finite_product {S : Set (Ideal (𝓞 F))} {K e C : ℝ} (he : 0 < e)
    (r : Places S K → ℕ) (x : Fˣ) (T : Finset (FinitePlace F))
    (hs : ∀ w : FinitePlace F, w ∉ T → w (x:F) = 1)
    (hp : ∀ j, 0 < arch IsTotallyReal.isReal (x:F)⁻¹ j)
    (v : Places S K → FinitePlace F) (hv : Function.Injective v)
    (hvT : ∀ q, v q ∈ T) (a d : FinitePlace F → ℝ)
    (ha : ∀ w ∈ T, 0 ≤ a w)
    (good : ∀ q, a (v q) ≤ ((r q:ℝ)+1)*√(v q (x:F)))
    (bad : ∀ w ∈ T \ univ.image v, a w ≤ d w * √(w (x:F)))
    (cost : (∏ w ∈ T \ univ.image v, d w) ≤ C) (hc : 0 ≤ C) :
    (∏ w ∈ T, a w) ≤ (C*divisorCost F e)*(Ideal.absNorm (idealIndex r):ℝ)^e *
      ∏ j, √(arch IsTotallyReal.isReal (x:F)⁻¹ j) := by
  let P := univ.image v
  have ht : P ⊆ T := image_subset_iff.mpr fun q _ => hvT q
  have h1 : (∏ w ∈ P, a w) ≤ (divisorCost F e*(Ideal.absNorm (idealIndex r):ℝ)^e) *
      ∏ w ∈ P, √(w (x:F)) := by
    unfold P
    rw [prod_image hv.injOn,prod_image hv.injOn]
    refine (prod_le_prod (fun q _ => ha _ (hvT q)) (fun q _ => good q)).trans ?_
    rw [prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right (divisor_global he r) (prod_nonneg fun _ _ => sqrt_nonneg _)
  have h2 : (∏ w ∈ T \ P, a w) ≤ C * ∏ w ∈ T \ P, √(w (x:F)) := by
    refine (prod_le_prod (fun w hw => ha _ (mem_sdiff.mp hw).1) bad).trans ?_
    rw [prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right cost (prod_nonneg fun _ _ => sqrt_nonneg _)
  rw [← finite_roots x T hs hp,← prod_sdiff ht,← prod_sdiff ht (f := fun w => √(w (x:F)))]
  refine (mul_le_mul h2 h1 (prod_nonneg fun w hw => ha _ (ht hw))
    (mul_nonneg hc (prod_nonneg fun _ _ => sqrt_nonneg _))).trans_eq ?_
  ring

end QuadraticTwists.Hilbert.Hecke
