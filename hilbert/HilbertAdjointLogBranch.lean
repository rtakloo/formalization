import HilbertAdjointThreeCircles
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! §29, lines 6920–6940. A logarithm normalized at the center by
uniform radial subdivision, followed by continuation of the Euler branch. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Metric Set Real Filter Topology

theorem adjoint_disk_log (L : ℂ → ℂ) (c a : ℂ) (R : ℝ) (hr : 0 < R)
    (hd : DifferentiableOn ℂ L (closedBall c R))
    (hn : ∀ z ∈ closedBall c R, L z ≠ 0) (ha : Complex.exp a = L c) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (closedBall c R) ∧ f c = a ∧
      ∀ z ∈ closedBall c R, Complex.exp (f z) = L z := by
  have hc := mem_closedBall_self (x := c) hr.le
  have hcomp := isCompact_closedBall c R
  obtain ⟨x,hx,hmin⟩ := hcomp.exists_isMinOn ⟨c,hc⟩ hd.continuousOn.norm
  obtain ⟨δ,hδ,hun⟩ := uniformContinuousOn_iff.mp
    (hcomp.uniformContinuousOn_of_continuous hd.continuousOn) _ (norm_pos_iff.mpr (hn x hx))
  obtain ⟨N,hN⟩ := exists_nat_gt (R/δ)
  have hp : 0 < (N : ℝ) := (div_pos hr hδ).trans hN
  let p (n : ℕ) (z : ℂ) := c + (↑((n : ℝ)/N) : ℂ) * (z-c)
  have pc (n) : p n c = c := by simp [p]
  have pm (n : ℕ) (hh : n ≤ N) : MapsTo (p n) (closedBall c R) (closedBall c R) := by
    intro z hz
    unfold p
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_mul,
      Complex.norm_of_nonneg (by positivity : (0:ℝ) ≤ n/N),← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg ((div_le_one hp).mpr (by exact_mod_cast hh))).trans hz
  have df (n : ℕ) (hh : n ≤ N) : DifferentiableOn ℂ (fun z => L (p n z)) (closedBall c R) :=
    hd.comp (show Differentiable ℂ (p n) by unfold p; fun_prop).differentiableOn (pm n hh)
  have step (n : ℕ) (hh : n ≤ N) : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (closedBall c R) ∧
      f c = a ∧ ∀ z ∈ closedBall c R, Complex.exp (f z) = L (p n z) := by
    induction n with
    | zero => exact ⟨fun _ => a,differentiableOn_const _,rfl,fun z _ => by simpa [p] using ha⟩
    | succ n ih =>
      have hl := Nat.le_of_succ_le hh
      obtain ⟨f,hf,fc,ef⟩ := ih hl
      let q := fun z => L (p (n+1) z) / L (p n z)
      have hs (z) (hz : z ∈ closedBall c R) : q z ∈ Complex.slitPlane := by
        have hz' := pm n hl hz
        have ds : dist (p (n+1) z) (p n z) < δ := by
          rw [dist_eq_norm,show p (n+1) z - p n z = (z-c)/(N:ℂ) by unfold p; push_cast; ring,
            norm_div,Complex.norm_natCast,← dist_eq_norm,div_lt_iff₀ hp,mul_comm]
          exact (mem_closedBall.mp hz).trans_lt ((div_lt_iff₀ hδ).mp hN)
        apply Complex.ball_one_subset_slitPlane
        unfold q
        rw [mem_ball,dist_eq_norm,div_sub_one (hn _ hz'),norm_div,div_lt_one (norm_pos_iff.mpr (hn _ hz')),
          ← dist_eq_norm]
        exact (hun _ (pm _ hh hz) _ hz' ds).trans_le (hmin hz')
      have dq : DifferentiableOn ℂ q (closedBall c R) :=
        (df _ hh).div (df _ hl) (fun z hz => hn _ (pm _ hl hz))
      refine ⟨_,hf.add (dq.clog hs),?_,?_⟩
      · simp [q,pc,fc,div_self (hn _ hc)]
      · intro z hz
        change Complex.exp (f z + Complex.log (q z)) = _
        rw [Complex.exp_add,ef z hz,Complex.exp_log (Complex.slitPlane_ne_zero (hs z hz))]
        exact mul_div_cancel₀ _ (hn _ (pm _ hl hz))
  obtain ⟨f,hf,fc,ef⟩ := step N le_rfl
  exact ⟨f,hf,fc,fun z hz => by simpa [p,div_self (show (N : ℂ) ≠ 0 by exact_mod_cast hp.ne')] using ef z hz⟩

theorem adjoint_log_match (f g : ℂ → ℂ) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball c r)) (hg : DifferentiableOn ℂ g (ball c r))
    (he : ∀ z ∈ ball c r, Complex.exp (f z) = Complex.exp (g z)) (hc : f c = g c) :
    EqOn f g (ball c r) := by
  apply isOpen_ball.eqOn_of_deriv_eq (convex_ball c r).isPreconnected hf hg _ (mem_ball_self hr) hc
  intro z hz
  have hn := isOpen_ball.mem_nhds hz
  have a := (hf.differentiableAt hn).hasDerivAt.cexp
  have b := (hg.differentiableAt hn).hasDerivAt.cexp
  have eq : (fun w => Complex.exp (f w)) =ᶠ[𝓝 z] (fun w => Complex.exp (g w)) :=
    eventually_of_mem hn he
  have v := a.unique (b.congr_of_eventuallyEq eq)
  rw [he z hz] at v
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) v

/-- The Euler logarithm E is needed only in its domain of absolute convergence.
The polynomial estimate and nonvanishing refer to the deleted L-function. -/
theorem adjoint_subpower_strip (η A B ε : ℝ) (hη : 0 < η) (hs : η < 1/8)
    (hb : 0 < B) (he : 0 < ε) :
    ∀ᶠ K : ℝ in atTop, ∀ (L E : ℂ → ℂ),
    let S := {z : ℂ | 1-η ≤ z.re ∧ |z.im| ≤ 2*(log K)^2}
    DifferentiableOn ℂ L S → (∀ z ∈ S, L z ≠ 0) →
    (∀ z ∈ S, ‖L z‖ ≤ K^B) →
    DifferentiableOn ℂ E {z | 1 < z.re} →
    (∀ z : ℂ, 1 < z.re → Complex.exp (E z) = L z) →
    (∀ z : ℂ, 3/2 ≤ z.re → ‖E z‖ ≤ A) →
    ∀ y : ℂ, 1-η/4 ≤ y.re → |y.im| ≤ (log K)^2 → ‖L y‖ ≤ K^ε := by
  let D := max A (B+1)
  have hD : B < D := lt_of_lt_of_le (by linarith : B < B+1) (le_max_right _ _)
  filter_upwards [adjoint_log_subpower η A D ε hη (hb.trans hD) (le_max_left _ _) he,
    eventually_ge_atTop (exp 2),eventually_ge_atTop (exp (A/ε))] with K hsub hk hA
  intro L E S hd hn hu hdE hex hE y hy ht
  have hp := (exp_pos _).trans_le hk
  have hl : 2 ≤ log K := (le_log_iff_exp_le hp).mpr hk
  by_cases hy' : 3/2 ≤ y.re
  · rw [← hex y (by linarith),Complex.norm_exp,Real.rpow_def_of_pos hp]
    exact exp_le_exp.mpr (((Complex.re_le_norm _).trans (hE y hy')).trans
      ((div_le_iff₀ he).mp ((le_log_iff_exp_le hp).mpr hA)))
  let c : ℂ := ⟨2,y.im⟩
  let R := 1+3*η/4
  have hc : c.re = 2 := rfl
  have re (z : ℂ) : |z.re-2| ≤ dist z c := by
    rw [← hc,← Complex.sub_re,dist_eq_norm]
    exact Complex.abs_re_le_norm _
  have sub : closedBall c R ⊆ S := by
    intro z hz
    have v := mem_closedBall.mp hz
    unfold R at v
    have im : |z.im-y.im| ≤ dist z c := by
      change |z.im-c.im| ≤ dist z c
      rw [← Complex.sub_im,dist_eq_norm]
      exact Complex.abs_im_le_norm _
    have i := abs_le.mp (im.trans v)
    have t := abs_le.mp ht
    constructor
    · linarith [(abs_le.mp ((re z).trans v)).1]
    · apply abs_le.mpr
      constructor <;> nlinarith
  obtain ⟨f,df,fc,ef⟩ := adjoint_disk_log L c (E c) R (by unfold R; positivity)
    (hd.mono sub) (fun z hz => hn z (sub hz)) (hex c (by rw [hc]; norm_num))
  have inner : ball c 1 ⊆ closedBall c R :=
    (ball_subset_ball (by unfold R; linarith : 1 ≤ R)).trans ball_subset_closedBall
  have right : ball c 1 ⊆ {z : ℂ | 1 < z.re} := by
    intro z hz
    change 1 < z.re
    linarith [(abs_lt.mp ((re z).trans_lt (mem_ball.mp hz))).1]
  have eq := adjoint_log_match f E c 1 one_pos (df.mono inner) (hdE.mono right)
    (fun z hz => (ef _ (inner hz)).trans (hex z (right hz)).symm) fc
  have dy : dist y c ≤ 1+η/4 := by
    rw [dist_eq_norm,show y-c = (↑(y.re-2) : ℂ) by apply Complex.ext <;> simp [c],Complex.norm_real,
      Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [← ef y (mem_closedBall.mpr (dy.trans (by unfold R; linarith)))]
  apply hsub f c (df.mono ball_subset_closedBall) _ _ y dy
  · intro z hz
    have hz' := ball_subset_closedBall hz
    have v := hu z (sub hz')
    rw [← ef z hz',Complex.norm_exp,Real.rpow_def_of_pos hp,mul_comm] at v
    exact (exp_le_exp.mp v).trans_lt (mul_lt_mul_of_pos_right hD (by linarith))
  · intro z hz
    rw [eq (show z ∈ ball c 1 from hz.trans_lt (by norm_num))]
    exact hE z (by linarith [(abs_le.mp ((re z).trans hz)).1])

end QuadraticTwists.Hilbert.Hecke
