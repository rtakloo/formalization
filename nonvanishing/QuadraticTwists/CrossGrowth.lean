import QuadraticTwists.CrossLimit

/-! Uniform polynomial growth in §20.3. Split directly at the moving width J.
In the inner region the exponential is bounded since J² ≤ U. In the outer
region the line coordinates absorb the full polynomial loss in J. -/
noncomputable section
namespace QuadraticTwists.Exceptions.PairEuler.MovingPair
open Filter Topology DirichletCharacter

def growthConstant : ℝ :=
  Real.exp (40 * Real.log 2 + 3328 * Ratio.zeta32) +
    Real.exp 32 * Real.exp (1056 * Ratio.zeta32)

theorem correction_growth (a : MovingPair) {U : ℝ} (hu : 1 ≤ U) (hw : a.width^2 ≤ U)
    {z w : ℂ} (hz : 0 < z.re) (hv : 0 < w.re) :
    ‖crossG a.P a.ψ (z/U) (w/U) / crossBase a.P a.ψ‖ ≤
      growthConstant * (1 + ‖z‖ + ‖w‖)^256 := by
  have hu0 : 0 < U := by linarith
  have hp (x : ℂ) (hx : 0 < x.re) : 0 < (x/U).re := by
    simp [div_eq_mul_inv, ← Complex.ofReal_inv, hx, hu0]
  have h := cross_bounds a.P a.ψ a.primes (hp z hz) (hp w hv)
  have hj : 1 ≤ a.width := by simp [width, Ratio.splitJ]
  have hj0 : 0 ≤ a.width := by linarith
  have hs : 1 ≤ 1 + ‖z‖ + ‖w‖ := by linarith [norm_nonneg z, norm_nonneg w]
  unfold growthConstant
  rw [add_mul]
  rcases le_total (‖z‖ + ‖w‖) a.width with hi | ho
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    apply le_trans _ (le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ hs))
    have hn := norm_sub_norm_le (crossG a.P a.ψ (z/U) (w/U) / crossBase a.P a.ψ) 1
    rw [norm_one] at hn
    apply sub_le_sub_iff_right (1:ℝ) |>.mp
    apply (hn.trans h.1).trans
    refine sub_le_sub ?_ le_rfl
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hzeta : 0 ≤ Ratio.zeta32 := tsum_nonneg (fun _ => by positivity)
    rw [Real.exp_le_exp, norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0,
      ← add_div, div_mul_eq_mul_div, div_le_iff₀ hu0]
    change (‖z‖ + ‖w‖) * (8 * (4 * Real.log 2 * a.width + Real.log 2) +
      3328 * Ratio.zeta32) ≤ _
    have h1 := mul_le_mul_of_nonneg_right hi hj0
    have h2 : (‖z‖ + ‖w‖)*a.width ≤ U := h1.trans (by nlinarith)
    have h3 : ‖z‖ + ‖w‖ ≤ U := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left h2 hl, mul_le_mul_of_nonneg_left h3 hl,
      mul_le_mul_of_nonneg_left h3 hzeta]
  · refine le_add_of_nonneg_of_le (by positivity) (h.2.trans ?_)
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hj0 (by linarith) _) (by positivity)


theorem kernel_growth (a : ℕ → MovingPair) {C θ : ℝ} (hH : Ratio.Hadamard C)
    (hθ : 0 < θ) {K t : ℕ → ℝ} (hK : Tendsto K atTop atTop)
    (ht : Tendsto t atTop atTop) (htK : ∀ᶠ k in atTop, t k ≤ K k)
    (hg : ∀ᶠ k in atTop, (a k).good θ (K k) (t k))
    (hw : ∀ᶠ k in atTop, (a k).width^2 ≤ θ * Real.log (K k)) :
    ∀ᶠ k in atTop, ∀ z w : ℂ, z.re = 1 → w.re = 1 →
      ‖crossKernel (a k).P (a k).ψ (θ * Real.log (K k)) z w‖ ≤
        (3 * 3 * (2 * Real.exp 48) * growthConstant) * (1 + ‖z‖ + ‖w‖)^352 := by
  have hu : Tendsto (fun k => θ * Real.log (K k)) atTop atTop :=
    (Real.tendsto_log_atTop.comp hK).const_mul_atTop hθ
  filter_upwards [hu.eventually (eventually_ge_atTop 1),hg,hw,Ratio.ratio_majorant hH hθ hK ht htK]
    with k hk hgood hj hr
  intro z w hz hv
  have hp {x : ℂ} (hx : x.re = 1) :
      ‖riemannZeta (1+x/((θ * Real.log (K k) : ℝ) : ℂ))/((θ * Real.log (K k) : ℝ) : ℂ)‖ ≤ 3 := by
    have h0 : 0 < θ * Real.log (K k) := by linarith
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0, div_le_iff₀ h0]
    exact Ratio.zeta_shift hk hx
  have hratio := hr _ (a k).ψ hgood.1 hgood.2.1 hgood.2.2 z w hz hv
  have hcorr := correction_growth (a k) hk hj (z := z) (w := w) (by rw [hz]; norm_num)
    (by rw [hv]; norm_num)
  simp only [crossKernel, norm_mul]
  refine (mul_le_mul (mul_le_mul (mul_le_mul (hp hz) (hp hv) (norm_nonneg _) (by norm_num))
    hratio (norm_nonneg _) (by norm_num)) hcorr (norm_nonneg _) (by positivity)).trans ?_
  rw [show (352 : ℕ) = 96 + 256 by decide, pow_add]
  exact le_of_eq (by ac_rfl)

end QuadraticTwists.Exceptions.PairEuler.MovingPair
