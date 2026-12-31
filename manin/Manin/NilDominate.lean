import Manin.NilSandwich
import Manin.NilWeighted

/-! Section 6. A pointwise error majorant on the adelic space gives
a common bound for sharp and smooth normalized sums. -/

namespace Manin

variable {P A V : Type*} {f g c : A → ℂ}

/-- Only the real part of the majorant enters the comparison. The denominator
is shared by all sums, so the statement also holds when it vanishes. -/
theorem nil_sum_dominate (s : Finset P) (x : P → A) (w : P → ℂ) (d : ℂ)
    (he : ∀ a, ‖f a - g a‖ ≤ (c a).re) :
    ‖(∑ i ∈ s, f (x i) * w i) / d - (∑ i ∈ s, g (x i) * w i) / d‖ ≤
      ‖(∑ i ∈ s, c (x i) * (‖w i‖ : ℂ)) / d‖ := by
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, norm_div]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans
    (le_trans ?_ (Complex.re_le_norm _))) (norm_nonneg _)
  rw [Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sub_mul, norm_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_right (he (x i)) (norm_nonneg _)

variable [MeasurableSpace A] [MeasurableSpace V] [SMul ℝ V]
    (D : CountingData P A V) (ψ : V → ℂ)

theorem nil_angular_dominate (B : ℝ) (he : ∀ x, ‖f x - g x‖ ≤ (c x).re) :
    ‖nilAngular D f ψ B - nilAngular D g ψ B‖ ≤
      ‖nilAngular D c (fun v => (‖ψ v‖ : ℂ)) B‖ :=
  nil_sum_dominate (D.window B) D.adelic
    (fun i => ψ ((Real.log B)⁻¹ • D.multiheight i)) (scale D.b B : ℂ) he

theorem nil_smooth_dominate (W : ℝ → ℂ) (R B : ℝ) (he : ∀ x, ‖f x - g x‖ ≤ (c x).re) :
    ‖nilSmooth D f ψ W R B - nilSmooth D g ψ W R B‖ ≤
      ‖nilSmooth D c (fun v => (‖ψ v‖ : ℂ)) (fun x => (‖W x‖ : ℂ)) R B‖ := by
  simpa only [nilSmooth, norm_mul, Complex.ofReal_mul, mul_assoc] using
    nil_sum_dominate (D.window (B * Real.exp R)) D.adelic
      (fun i => ψ ((Real.log B)⁻¹ • D.multiheight i) * W (D.height i / B))
      (scale D.b B : ℂ) he

end Manin
