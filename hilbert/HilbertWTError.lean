import HilbertMainIdeals

/-! §28. Unnormalized spectral weights, with the WT error in the
form A m^(5/2+ε). All losses in the coefficients and count are visible. -/
namespace QuadraticTwists.Hilbert.Hecke
open Real Finset

theorem wt_error {ι P : Type*} (s : Finset ι) (v L : ι → ℝ)
    (t : Finset P) (x m : P → ℝ) (a : ι → P → ℝ)
    {X A B D ε : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (he : 0 ≤ ε)
    (hm : ∀ p ∈ t, 0 < m p) (hx : ∀ p ∈ t, m p ≤ X) (hd : ∀ p ∈ t, |x p| ≤ D)
    (tr : ∀ p ∈ t, |(∑ i ∈ s, v i * (a i p * L i)) - B / √(m p)| ≤
      A * m p ^ ((5:ℝ)/2+ε)) :
    |(∑ i ∈ s, v i * ((∑ p ∈ t, x p * a i p / √(m p)) * L i)) -
      B*(∑ p ∈ t, x p / m p)| ≤ t.card * (D*A*X^((2:ℝ)+ε)) := by
  let E := fun p => (∑ i ∈ s, v i * (a i p * L i)) - B / √(m p)
  have eq : (∑ i ∈ s, v i * ((∑ p ∈ t, x p * a i p / √(m p)) * L i)) -
      B*(∑ p ∈ t, x p / m p) = ∑ p ∈ t, x p / √(m p) * E p := by
    simp only [sum_mul,mul_sum]
    rw [sum_comm,← sum_sub_distrib]
    refine sum_congr rfl fun p hp => ?_
    unfold E
    rw [mul_sub,mul_sum]
    congr 1
    · exact sum_congr rfl fun _ _ => by ring
    · rw [div_mul_div_comm,Real.mul_self_sqrt (hm p hp).le]; ring
  rw [eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  have h := hm p hp
  rw [abs_mul,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  refine (mul_le_mul (div_le_div_of_nonneg_right (hd p hp) (sqrt_nonneg _))
    (tr p hp) (abs_nonneg _) (by positivity)).trans ?_
  rw [show (5:ℝ)/2+ε = 1/2+(2+ε) by ring, rpow_add h,← sqrt_eq_rpow]
  have hs := sqrt_pos.mpr h
  calc
    _ = D*A*m p^((2:ℝ)+ε) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow h.le (hx p hp) (by positivity))
      (by positivity)

end QuadraticTwists.Hilbert.Hecke
