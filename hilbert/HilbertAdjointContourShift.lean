import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Complex MeasureTheory Set
open scoped Interval Topology Real

namespace QuadraticTwists.Hilbert.Hecke

theorem adjoint_residue_edge {R : Set ℂ} {f g : ℂ → ℂ}
    (hf : ContinuousOn (dslope f 0) R) (hg : ∀ z ≠ 0, g z = f z / z)
    (p : ℝ → ℂ) (a b : ℝ) (d c : ℂ)
    (hp : ∀ x, HasDerivAt p d x) (hc : ∀ x, c * p x ∈ slitPlane)
    (hm : MapsTo p [[a,b]] R) :
    d * (∫ x in a..b, g (p x)) =
    d * (∫ x in a..b, dslope f 0 (p x)) + f 0 * (log (c * p b) - log (c * p a)) := by
  have hn (x) := slitPlane_ne_zero (hc x)
  have hne (x) : p x ≠ 0 := right_ne_zero_of_mul (hn x)
  have hcont : Continuous p := continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt
  have hi : IntervalIntegrable (fun x => d / p x) volume a b := (continuous_const (y := d) |>.div hcont hne).intervalIntegrable a b
  have hl : (∫ x in a..b, d / p x) = log (c * p b) - log (c * p a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
    intro x _
    simpa only [mul_div_mul_left _ _ (left_ne_zero_of_mul (hn x))] using
      ((hp x).const_mul c).clog_real (hc x)
  have hs : IntervalIntegrable (fun x => dslope f 0 (p x)) volume a b := (hf.comp hcont.continuousOn hm).intervalIntegrable
  rw [← hl]
  simp only [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add (hs.const_mul d) (hi.const_mul (f 0))]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [Function.comp_apply, hg _ (hne x), dslope_of_ne _ (hne x), slope_def_module,
    sub_zero, smul_eq_mul]
  field_simp [hne x]
  ring

theorem adjoint_residue_rectangle {a T : ℝ} (ha : a < 0) (ht : 0 < T)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Icc a 1 ×ℂ Icc (-T) T))
    (hg : ∀ z ≠ 0, g z = f z / z) :
    (∫ x : ℝ in a..1, g (x + ↑(-T) * I)) - (∫ x : ℝ in a..1, g (x + T * I)) +
    I * (∫ y : ℝ in -T..T, g (1 + y * I)) - I * (∫ y : ℝ in -T..T, g (a + y * I)) =
      2 * π * I * f 0 := by
  have h1 : a ≤ 1 := by linarith
  have h2 : -T ≤ T := by linarith
  have hn : Icc a 1 ×ℂ Icc (-T) T ∈ 𝓝 (0 : ℂ) :=
    Filter.inter_mem (continuous_re.continuousAt.preimage_mem_nhds
      (Icc_mem_nhds ha zero_lt_one)) (continuous_im.continuousAt.preimage_mem_nhds
      (Icc_mem_nhds (neg_neg_of_pos ht) ht))
  have hd := (Complex.differentiableOn_dslope hn).mpr hf
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (dslope f 0) (↑a + ↑(-T)*I) (1 + ↑T*I) (by simpa [uIcc_of_le h1, uIcc_of_le h2] using hd)
  simp [smul_eq_mul, ← neg_mul] at hrect
  have hr (x : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
    simpa using (ofRealCLM.hasDerivAt (x := x))
  have hh (u : ℝ) (hu : u ≠ 0) (hu' : u ∈ Icc (-T) T) :=
    adjoint_residue_edge hd.continuousOn hg (fun x => x + u * I) a 1 1 1
      (fun x => (hr x).add_const _) (by simp [mem_slitPlane_iff, hu])
      (by simp [MapsTo, mem_reProdIm, uIcc_of_le h1, hu'])
  have hb := hh (-T) (neg_ne_zero.mpr ht.ne') ⟨le_rfl,h2⟩
  have hu := hh T ht.ne' ⟨h2,le_rfl⟩
  have hv := adjoint_residue_edge hd.continuousOn hg (fun y => 1 + y * I) (-T) T I 1
    (fun x => by simpa using ((hr x).mul_const I).const_add 1)
    (by simp [mem_slitPlane_iff])
    (by simp [MapsTo, mem_reProdIm, uIcc_of_le h2, h1])
  have hw := adjoint_residue_edge hd.continuousOn hg (fun y => a + y * I) (-T) T I (-1)
    (fun x => by simpa using ((hr x).mul_const I).const_add (a : ℂ))
    (by simp [mem_slitPlane_iff, ha])
    (by simp [MapsTo, mem_reProdIm, uIcc_of_le h2, h1])
  simp only [one_mul, neg_one_mul, ofReal_one, ofReal_neg] at hb hu hv hw ⊢
  have htop : 0 < (↑a + ↑T * I).im := by simpa
  have hbot : (↑a + -↑T * I).im < 0 := by simpa
  simp only [Complex.log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos htop,
    arg_neg_eq_arg_add_pi_of_im_neg hbot, ofReal_add, ofReal_sub] at hb hu hv hw
  linear_combination hb - hu + hv - hw + hrect

/-- §29, lines 6950–6958. Shift through the simple Gamma pole, keeping both
horizontal sides. F is the continued quotient in the shifted variable. -/
theorem adjoint_finite_contour_shift {a T Y : ℝ} (ha' : -1 < a) (ha : a < 0)
    (ht : 0 < T) (hy : 0 < Y) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Icc a 1 ×ℂ Icc (-T) T)) :
    let g := fun s : ℂ => F s * (Y : ℂ)^s * Gamma s
    (∫ x : ℝ in a..1, g (x + ↑(-T) * I)) - (∫ x : ℝ in a..1, g (x + T * I)) +
    I * (∫ y : ℝ in -T..T, g (1 + y * I)) - I * (∫ y : ℝ in -T..T, g (a + y * I)) =
      2 * π * I * F 0 := by
  intro g
  let f := fun s : ℂ => F s * (Y : ℂ)^s * Gamma (s+1)
  have hf : DifferentiableOn ℂ f (Icc a 1 ×ℂ Icc (-T) T) := by
    intro s hs
    have hd : DifferentiableAt ℂ Gamma (s+1) := by
      apply Complex.differentiableAt_Gamma
      intro m hm
      have e := congrArg Complex.re hm
      simp at e
      linarith [hs.1.1, Nat.cast_nonneg (α := ℝ) m]
    exact ((hF s hs).mul (differentiableAt_id.const_cpow
      (Or.inl (ofReal_ne_zero.mpr hy.ne'))).differentiableWithinAt).mul
        (hd.comp s (differentiableAt_id.add_const 1)).differentiableWithinAt
  have hg (s : ℂ) (hs : s ≠ 0) : g s = f s / s := by
    unfold g f
    rw [Gamma_add_one s hs, eq_div_iff hs]
    ring
  have h0 : f 0 = F 0 := by simp [f]
  rw [← h0]
  exact adjoint_residue_rectangle ha ht hf hg

end QuadraticTwists.Hilbert.Hecke
