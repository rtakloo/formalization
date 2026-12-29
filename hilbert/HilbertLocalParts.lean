import HilbertTower

/-! §27. Local integration by parts. Integrate the derivative of the
compact product so that no global continuation of 1/p' is required. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Oscillation
open MeasureTheory Complex Filter
open scoped ContDiff

theorem local_parts {p d : ℝ → ℝ} {f : ℝ → ℂ} {C : ℝ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) (hC : 0 ≤ C)
    (hp : ∀ x ∈ tsupport f, HasDerivAt p (d x) x ∧ ContDiffAt ℝ 1 p x ∧ ContDiffAt ℝ 1 d x ∧
      d x ≠ 0 ∧ 1/|d x| ≤ C ∧ |deriv d x|/|d x|^2 ≤ C) :
    ‖osc p f‖ ≤ ((∫ x, ‖deriv f x‖) + ∫ x, ‖f x‖) * C := by
  let Q := fun x => f x / (d x : ℂ)
  let G := wave p * Q
  let T := fun x => wave p x * f x * I
  have off (x) (hx : x ∉ tsupport f) : G =ᶠ[nhds x] (fun _ => 0) := by
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [G,Q,hy]
  have hgc : HasCompactSupport G := by
    apply hc.mono'
    intro x hx
    exact by_contra fun h => hx ((off x h).eq_of_nhds)
  have hgd : ContDiff ℝ 1 G := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport f
    · obtain ⟨_,h,hd,hn,_⟩ := hp x hx
      have hq : ContDiffAt ℝ 1 Q x := by
        simp only [Q,div_eq_mul_inv]
        exact hf.contDiffAt.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp x hd).inv (ofReal_ne_zero.mpr hn))
      exact (((Complex.ofRealCLM.contDiff.contDiffAt.comp x
        h).mul contDiffAt_const).cexp).mul hq
    exact contDiffAt_const.congr_of_eventuallyEq (off x hx)
  have hi := (hgd.continuous_deriv le_rfl).integrable_of_hasCompactSupport
    (μ := volume) hgc.deriv
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x => (hgd.differentiable le_rfl x).hasDerivAt) hi
    (hgd.continuous.integrable_of_hasCompactSupport hgc)
  have ht : Continuous T := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ tsupport f
    · exact ((((hp x hx).1.ofReal_comp.mul_const I).cexp.continuousAt.mul
        hf.continuous.continuousAt).mul continuousAt_const)
    apply (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [T,hy]
  have hti : Integrable T := ht.integrable_of_hasCompactSupport (hc.mono' (by
    intro x hx
    apply by_contra
    intro h
    exact hx (by simp [T,(not_mem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds])))
  have hb (x) : ‖deriv G x - T x‖ ≤ (‖deriv f x‖+‖f x‖)*C := by
    by_cases hx : x ∈ tsupport f
    · obtain ⟨h,_,hd,hn,h₁,h₂⟩ := hp x hx
      have hn' := ofReal_ne_zero.mpr hn
      have hq := (hf.differentiable le_rfl x).hasDerivAt.div
        (hd.differentiableAt le_rfl).hasDerivAt.ofReal_comp hn'
      have hw := (h.ofReal_comp.mul_const I).cexp
      have he : deriv G x = _ := (hw.mul hq).deriv
      rw [he]
      change ‖wave p x * ((d x : ℂ)*I) * Q x + wave p x * _ - T x‖ ≤ _
      have ht' : wave p x * ((d x : ℂ)*I) * Q x = T x := by
        unfold T Q
        field_simp
        ring
      rw [ht',add_sub_cancel_left,norm_mul,wave_norm,one_mul]
      simpa using quotient_point (a := f x) (b := deriv f x) (e := deriv d x) (L := 1) (C := C) hn (by simpa using h₁) (by simpa using h₂)
    rw [(off x hx).deriv_eq,deriv_const]
    simp only [T,(not_mem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds,Pi.zero_apply,
      mul_zero,zero_mul,sub_zero,norm_zero]
    positivity
  have hm := (((hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport
    (μ := volume) hc.deriv).norm.add (hf.continuous.integrable_of_hasCompactSupport hc).norm).mul_const C
  have H := (norm_integral_le_integral_norm _).trans (integral_mono (hi.sub hti).norm hm hb)
  simp only [Pi.sub_apply,Pi.add_apply] at H
  rw [integral_sub hi hti,hz,zero_sub,norm_neg] at H
  unfold T at H
  rw [integral_mul_const,norm_mul,norm_I,mul_one,integral_mul_const,integral_add
    ((hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv).norm
    (hf.continuous.integrable_of_hasCompactSupport hc).norm] at H
  exact H

end QuadraticTwists.Hilbert.Oscillation
