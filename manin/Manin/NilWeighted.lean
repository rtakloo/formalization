import Manin.ProductWeights
import Manin.ComplexTranslate

/-! §6. Complex-valued weights in the height variable. The factor exp z
in the displacement test cancels the inverse height and contributes
the missing factor 1/B in the normalization of (5). -/

namespace Manin

open MeasureTheory Filter Topology

variable {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V] [SMul ℝ V]

/-- Product sum in (4.8) with a complex displacement test. -/
noncomputable def complexProductSum (D : CountingData P A V) (φ : A → ℂ) (ψ : V → ℂ)
    (q : ℝ → ℂ) (R B : ℝ) : ℂ :=
  (∑ x ∈ D.window (B * Real.exp R), φ (D.adelic x) * ψ ((Real.log B)⁻¹ • D.multiheight x) *
    (q (Real.log (D.height x) - Real.log B) / (D.height x : ℂ))) /
      ((Real.log B ^ (D.b - 1) : ℝ) : ℂ)

/-- Weighted sum with the normalization of (5) and cutoff R on the
logarithmic displacement. -/
noncomputable def nilSmooth (D : CountingData P A V) (φ : A → ℂ) (ψ : V → ℂ)
    (W : ℝ → ℂ) (R B : ℝ) : ℂ :=
  (∑ x ∈ D.window (B * Real.exp R), φ (D.adelic x) * ψ ((Real.log B)⁻¹ • D.multiheight x) *
    W (D.height x / B)) / (scale D.b B : ℂ)

theorem complexProductSum_parts (D : CountingData P A V) (φ : A → ℂ) (ψ : V → ℂ)
    (q : ℝ → ℂ) (R B : ℝ) :
    complexProductSum D φ ψ q R B =
      productSum D φ ψ (fun z => (q z).re) R B +
      productSum D φ ψ (fun z => (q z).im) R B * Complex.I := by
  unfold complexProductSum productSum
  rw [Finset.sum_div, Finset.sum_div, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Complex.ofReal_div]
  conv_lhs => rw [← Complex.re_add_im (q (Real.log (D.height x) - Real.log B))]
  ring

/-- Exact change of test. This only uses positive heights and B > 0. -/
theorem nilSmooth_eq_complexProductSum (D : CountingData P A V) (φ : A → ℂ) (ψ : V → ℂ)
    (W : ℝ → ℂ) (R : ℝ) {B : ℝ} (hB : 0 < B) :
    nilSmooth D φ ψ W R B =
      complexProductSum D φ ψ (fun z => (Real.exp z : ℂ) * W (Real.exp z)) R B := by
  rw [nilSmooth, complexProductSum, scale, Complex.ofReal_mul, ← div_div, Finset.sum_div]
  refine congrArg (fun a : ℂ => a / ((Real.log B ^ (D.b - 1) : ℝ) : ℂ)) ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : (D.height x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D.height_pos x).ne'
  rw [Real.exp_sub, Real.exp_log (D.height_pos x), Real.exp_log hB,
    Complex.ofReal_div, div_mul_eq_mul_div, div_right_comm, mul_div_cancel_left₀ _ hx,
    mul_div_assoc]

variable [TopologicalSpace A] [TopologicalSpace V] {D : CountingData P A V}
    {φ : A → ℂ} {ψ : V → ℂ} {R : ℝ}

/-- Linearity in the displacement test leaves the complex angular
coefficient unchanged. -/
theorem tendsto_complexProductSum (hv : VagueProducts D) (hφ : Continuous φ)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) {q : ℝ → ℂ}
    (hq : Continuous q) (hk : HasCompactSupport q) (hR : ∀ z, R < z → q z = 0) :
    Tendsto (complexProductSum D φ ψ q R) atTop (𝓝 ((∫ z, q z) * testConstant D φ ψ)) := by
  have hr := hv φ ψ hφ hψ hc (fun z => (q z).re) (Complex.continuous_re.comp hq)
    (hk.comp_left (g := Complex.re) Complex.zero_re) R (fun z hz => by simp [hR z hz])
  have hi := hv φ ψ hφ hψ hc (fun z => (q z).im) (Complex.continuous_im.comp hq)
    (hk.comp_left (g := Complex.im) Complex.zero_im) R (fun z hz => by simp [hR z hz])
  have ht := hr.add (hi.mul_const Complex.I)
  rw [mul_right_comm _ _ Complex.I, ← add_mul,
    integral_parts (hq.integrable_of_hasCompactSupport hk)] at ht
  exact ht.congr' (Eventually.of_forall fun B => (complexProductSum_parts D φ ψ q R B).symm)

/-- The regularity conditions concern W only on the positive half-line. -/
theorem tendsto_nilSmooth (hv : VagueProducts D) (hφ : Continuous φ)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) {W : ℝ → ℂ}
    (hq : Continuous (fun z : ℝ => (Real.exp z : ℂ) * W (Real.exp z)))
    (hk : HasCompactSupport (fun z : ℝ => (Real.exp z : ℂ) * W (Real.exp z)))
    (hR : ∀ z : ℝ, R < z → W (Real.exp z) = 0) :
    Tendsto (nilSmooth D φ ψ W R) atTop
      (𝓝 ((∫ z : ℝ, (Real.exp z : ℂ) * W (Real.exp z)) * testConstant D φ ψ)) := by
  refine (tendsto_complexProductSum hv hφ hψ hc hq hk (R := R)
    (fun z hz => by simp [hR z hz])).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  exact (nilSmooth_eq_complexProductSum D φ ψ W R hB).symm

end Manin
