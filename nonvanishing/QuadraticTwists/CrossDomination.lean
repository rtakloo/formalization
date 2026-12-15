import QuadraticTwists.CrossGrowth

/-! The majorant and measurability for the normalized double integral. -/
noncomputable section
namespace QuadraticTwists.Exceptions.PairEuler.MovingPair
open MeasureTheory Filter Topology Complex Exceptions.Laplace DirichletCharacter
open scoped ContDiff

def line (t : ℝ) : ℂ := 1 + t * I

theorem line_re (t : ℝ) : (line t).re = 1 := by simp [line]

theorem kernel_continuous (a : MovingPair) {U : ℝ} (hu : 0 < U) :
    Continuous (fun q : ℝ × ℝ => crossKernel a.P a.ψ U (line q.1) (line q.2)) := by
  let T := fun (x : ℕ × ℕ) (q : ℝ × ℝ) => crossCoeff a.P a.ψ x.1 x.2 *
    (x.1:ℂ)^(-shifted U q.1) * (x.2:ℂ)^(-shifted U q.2)
  have hc : ∀ x, Continuous (T x) := by
    intro x
    have hn (t : ℝ) : -shifted U t ≠ 0 := neg_ne_zero.mpr fun e =>
      (shifted_pos hu t).ne' (by rw [e]; rfl)
    refine (continuous_const.mul ?_).mul ?_
    · exact Continuous.const_cpow (by unfold shifted; fun_prop) (.inr fun q => hn q.1)
    · exact Continuous.const_cpow (by unfold shifted; fun_prop) (.inr fun q => hn q.2)
  let s := shifted U 0
  have hs : 0 < s.re := shifted_pos hu _
  have h0 (t : ℝ) : (shifted U t).re = s.re := by simp [s, shifted, Complex.div_re]
  have hsum : Summable fun x => ‖T x (0,0)‖ := by
    let e := fun p : ℕ => entries a.i a.j a.P (a.ψ p) p
    have hb : ∀ p : ℕ, p.Prime → ‖(e p).1‖ ≤ 4/p ∧ ‖(e p).2.1‖ ≤ 4/p ∧ ‖(e p).2.2‖ ≤ 4/p :=
      fun p hp => entries_bound _ _ _ hp (norm_le_one a.ψ p)
    have h := pairF_summable (fun p => (e p).1 * (p:ℂ)^(-s))
      (fun p => (e p).2.1 * (p:ℂ)^(-s))
      (fun p => (e p).2.2 * ((p:ℂ)^(-s) * (p:ℂ)^(-s))) (pairD_summable hb hs hs)
    refine h.congr fun x => ?_
    rw [← pairF_twist]
    rfl
  have hcont := continuous_tsum hc hsum (by
    intro x q
    simp only [T, norm_mul]
    rw [norm_cpow_line x.1 (h0 q.1) (shifted_pos hu _).ne',
      norm_cpow_line x.2 (h0 q.2) (shifted_pos hu _).ne'])
  refine (continuous_const (y := LFunction a.ψ 1 / ((U:ℂ)^2 * crossBase a.P a.ψ)) |>.mul hcont).congr ?_
  intro q
  unfold T
  rw [cross_factor a.P a.ψ (shifted_pos hu q.1) (shifted_pos hu q.2)]
  simp only [crossKernel, shifted, line, div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring_nf

theorem weighted_lap {h : ℝ → ℝ} (hd : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) (n : ℕ) :
    Integrable (fun t : ℝ => ‖lap h (line t)‖ * (1 + |t|)^n) := by
  obtain ⟨C,hC,hb⟩ := lap_decay hd hs 1 (n+2)
  have hi : Integrable (fun t : ℝ => (1 + ‖t‖)^(-(2:ℝ))) :=
    integrable_one_add_norm (by norm_num)
  have hc : Continuous (fun t : ℝ => ‖lap h (line t)‖ * (1 + |t|)^n) :=
    (lap_continuous_line hd hs 1).norm.mul (by fun_prop)
  refine (hi.const_mul C).mono' hc.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    Real.rpow_neg (by positivity), Real.rpow_two]
  apply (mul_le_mul_of_nonneg_right (hb t) (by positivity : 0 ≤ (1+|t|)^n)).trans
  rw [pow_add]
  exact le_of_eq (by have : 0 < 1 + |t| := by positivity
                     field_simp; ring)


def integrand (a : MovingPair) (U : ℝ) (h : ℝ → ℝ) (q : ℝ × ℝ) : ℂ :=
  lap h (line q.1) * lap h (line q.2) * crossKernel a.P a.ψ U (line q.1) (line q.2)

theorem line_bound (t : ℝ) : ‖line t‖ ≤ 1 + |t| := by
  unfold line
  apply (norm_add_le _ _).trans
  simp [norm_mul]

theorem integrand_bound (a : MovingPair) (U : ℝ) (h : ℝ → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hg : ∀ z w : ℂ, z.re = 1 → w.re = 1 →
      ‖crossKernel a.P a.ψ U z w‖ ≤ B * (1 + ‖z‖ + ‖w‖)^352) (q : ℝ × ℝ) :
    ‖a.integrand U h q‖ ≤ (B * 3^352) *
      ((‖lap h (line q.1)‖ * (1 + |q.1|)^352) * (‖lap h (line q.2)‖ * (1 + |q.2|)^352)) := by
  have h0 : 1 + ‖line q.1‖ + ‖line q.2‖ ≤ 3 * (1+|q.1|) * (1+|q.2|) := by
    nlinarith [line_bound q.1,line_bound q.2,abs_nonneg q.1,abs_nonneg q.2,
      mul_nonneg (abs_nonneg q.1) (abs_nonneg q.2)]
  rw [integrand, norm_mul, norm_mul]
  apply (mul_le_mul_of_nonneg_left ((hg _ _ (line_re q.1) (line_re q.2)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h0 352) hb))
    (by positivity : 0 ≤ ‖lap h (line q.1)‖ * ‖lap h (line q.2)‖)).trans
  rw [mul_pow, mul_pow]
  exact le_of_eq (by ac_rfl)

theorem width_small (a : ℕ → MovingPair) {U : ℕ → ℝ} (hu : Tendsto U atTop atTop)
    (hw : ∀ᶠ k in atTop, (a k).width^2 ≤ U k) :
    Tendsto (fun k => (a k).width / U k) atTop (𝓝 0) := by
  have h : Tendsto (fun k => ((a k).width / U k)^2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k => sq_nonneg _) ?_
      (tendsto_inv_atTop_zero.comp hu)
    filter_upwards [hu.eventually (eventually_gt_atTop 0),hw] with k hk hk'
    simp only [Function.comp_apply,div_pow]
    rw [div_le_iff₀ (by positivity),sq (U k),← mul_assoc,inv_mul_cancel₀ hk.ne',one_mul]
    exact hk'
  refine squeeze_zero' ?_ ?_ (show Tendsto (fun k => Real.sqrt (((a k).width / U k)^2)) atTop (𝓝 0) from by simpa using h.sqrt)
  · filter_upwards [hu.eventually (eventually_gt_atTop 0)] with k hk
    unfold width
    positivity
  · exact Eventually.of_forall fun k => by rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _

end QuadraticTwists.Exceptions.PairEuler.MovingPair
