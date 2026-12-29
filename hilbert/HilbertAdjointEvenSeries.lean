import HilbertAdjointEnlarge
import HilbertWWSatakeTable

/-! §29, v1 lines 6771–6784. First differences of squared Hecke
coefficients work also at repeated roots. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset QuadraticTwists.Typical

theorem adjoint_even_difference (n : ℕ) (x : ℝ) :
    U (2*(n+1)) x = U (n+1) x ^ 2 - U n x ^ 2 := by
  rw [sq,sq,U_product_range,U_product_range,min_self,min_self,
    sum_range_succ' _ (n+1)]
  simp only [Nat.succ_sub_succ_eq_sub,tsub_zero,two_mul]
  ring

theorem adjoint_even_shift (x r b : ℝ)
    (h : HasSum (fun n : ℕ => U n x ^ 2 * r ^ n) b) :
    HasSum (fun n : ℕ => U (2*n) x * r ^ n) (b * (1-r)) := by
  rw [← hasSum_nat_add_iff' 1]
  have t := (hasSum_nat_add_iff' 1).mpr h
  simp only [sum_range_one,mul_zero,U,one_pow,pow_zero,mul_one] at t ⊢
  rw [show b * (1-r) - 1 = (b-1) - b*r by ring]
  refine (t.sub (h.mul_right r)).congr_fun ?_
  intro n
  rw [adjoint_even_difference,pow_succ]
  ring

def adjointWeight (q x : ℝ) : ℝ := (1+q⁻¹) / ((1+q⁻¹)^2 - q⁻¹*x^2)

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

theorem adjoint_even_series (g : AdjointGoodData w) (A : ℝ)
    (hA : let r := (↑q : ℂ)⁻¹
          let a := (g.α : ℂ)
          (A : ℂ) = ((1-a^2*r)*(1-r)*(1-(a⁻¹)^2*r))⁻¹) :
    let x := 2 * (g.α:ℂ).re
    HasSum (fun n : ℕ => U (2*n) x * (q⁻¹)^n) (adjointWeight q x) ∧
      adjointWeight q x = A / adjointZetaTwo w := by
  intro x
  let a := (g.α : ℂ)
  let r := (↑q : ℂ)⁻¹
  have hp : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hr : ‖r‖ < 1 := by
    unfold r
    rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hp
  have hn : 1-r ≠ 0 := sub_ne_zero.mpr (by
    intro e
    rw [← e,norm_one] at hr
    exact lt_irrefl _ hr)
  have hm : a * a⁻¹ = 1 := mul_inv_cancel₀ g.α.ne_zero
  have hx : a + a⁻¹ = (x : ℂ) := ww_unitary_trace g.α g.ha
  have hd : (1+r)^2-r*(x:ℂ)^2 = (1-a^2*r)*(1-(a⁻¹)^2*r) := by
    rw [← hx]
    linear_combination (-2*r - r^2*(a*a⁻¹+1))*hm
  have hW : (↑(adjointWeight q x) : ℂ) =
      ((1+r) / ((1-a^2*r)*(1-r)*(1-(a⁻¹)^2*r))) * (1-r) := by
    simp only [adjointWeight,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one,
      Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow]
    rw [hd,mul_right_comm (1-a^2*r),← div_div _ _ (1-r),div_mul_cancel₀ _ hn]
  constructor
  · have hne := sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hp).ne'
    have hs : HasSum (fun n : ℕ => U n x ^ 2 * (q⁻¹)^n)
        (adjointWeight q x / (1-q⁻¹)) := by
      rw [← Complex.hasSum_ofReal,Complex.ofReal_div,hW,
        Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_inv,mul_div_cancel_right₀ _ hn]
      refine (adjoint_good_series a a⁻¹ r g.ha hm hr).congr_fun ?_
      intro n
      rw [satake_polynomial a a⁻¹ hm x hx,Complex.ofReal_mul,Complex.ofReal_pow,
        Complex.ofReal_pow,Complex.ofReal_inv]
    simpa only [div_mul_cancel₀ _ hne] using adjoint_even_shift x q⁻¹ _ hs
  · apply Complex.ofReal_injective
    rw [hW,Complex.ofReal_div,hA]
    simp only [adjointZetaTwo,Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_one,
      Complex.ofReal_pow,div_eq_mul_inv,inv_inv]
    unfold a r
    ring

end QuadraticTwists.Hilbert.Hecke
