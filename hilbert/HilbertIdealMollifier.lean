import HilbertProducts

/-! §28. An actual sum over ideals, valid for either the sharp cutoff
or an arbitrary weight supported up to X. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real QuadraticTwists.Squarefree QuadraticTwists.Hilbert.Primes
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X : ℝ}

def eligible (S : Set (Ideal (𝓞 F))) (X : ℝ) : Finset (Ideal (𝓞 F)) :=
  (univ.filter (fun m : Divisor (Places S X) => index normP m ≤ X)).image sf

theorem eligible_iff (I : Ideal (𝓞 F)) : I ∈ eligible S X ↔ goodProduct S X I := by
  simp only [eligible,mem_image,mem_filter,mem_univ,true_and,product_iff]

def bits (I : Ideal (𝓞 F)) : Divisor (Places S X) := fun q => decide (q.val ∣ I)

theorem bits_sf (m : Divisor (Places S X)) : bits (sf m) = m := by
  funext q
  simp [bits,sf_dvd]

def idealMollifier (w : Divisor (Places S X) → ℝ) (a : Ideal (𝓞 F) → ℝ) :=
  ∑ I ∈ eligible S X, xValue normP w (bits I) * a I / √(Ideal.absNorm I:ℝ)

theorem ideal_mollifier_eq (w : Divisor (Places S X) → ℝ) (a : Ideal (𝓞 F) → ℝ)
    (hw : ∀ d, X < index normP d → w d = 0)
    (ha : ∀ k : Places S X → ℕ, a (idealIndex k) = basis k (fun q => a q.val)) :
    idealMollifier w a =
      ∑ m, coeff normP w m * ∏ q, if m q then 1/√(normP q)*a q.val else 1 := by
  have hp (q : Places S X) : 1 < normP q := one_lt_two.trans_le (normP_lower q)
  unfold idealMollifier eligible
  rw [sum_image (fun _ _ _ _ h => sf_injective h),sum_filter]
  refine sum_congr rfl fun m _ => ?_
  split
  · rw [bits_sf,← coeff_mobius hp,sf_norm]
    have hv : a (sf m) = ∏ q, if m q then a q.val else 1 := by
      rw [sf,ha,basis]
      exact prod_congr rfl fun q _ => by cases h : m q <;> simp [h,QuadraticTwists.Typical.U]
    have hs : (∏ q, √(if m q then normP q else 1)) = √(index normP m) := by
      rw [← Real.sqrt_sq (show 0 ≤ ∏ q, √(if m q then normP q else 1) from
        prod_nonneg fun _ _ => sqrt_nonneg _), ← prod_pow]
      congr 1
      exact prod_congr rfl fun q _ => sq_sqrt (by split <;> linarith [hp q])
    rw [hv,← hs,div_eq_mul_inv,← prod_inv_distrib,mul_assoc,← prod_mul_distrib]
    congr 1
    exact prod_congr rfl fun q _ => by cases h : m q <;> simp [h,one_div,mul_comm]
  · next h => rw [coeff_zero hp hw m (lt_of_not_ge h),zero_mul]

end QuadraticTwists.Hilbert.Hecke
