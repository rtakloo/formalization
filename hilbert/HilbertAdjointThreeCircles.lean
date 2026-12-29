import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! §29, lines 6920–6940. Borel–Carathéodory via Schwarz, then
Hadamard's three-lines theorem on the exponential covering. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Metric Set Real Filter Topology Complex.HadamardThreeLines

theorem adjoint_borel (f : ℂ → ℂ) (c : ℂ) (R r B : ℝ)
    (hr : 0 < r) (hR : r < R) (hb : 0 < B)
    (hd : DifferentiableOn ℂ f (ball c R)) (hc : ‖f c‖ ≤ B)
    (hu : ∀ z ∈ ball c R, (f z).re < B) (y : ℂ) (hy : dist y c ≤ r) :
    ‖f y‖ ≤ (1 + 4*r/(R-r))*B := by
  let g := fun z => f z - f c
  let h := fun z => g z / ((↑(4*B) : ℂ) - g z)
  have eq (z) (hz : z ∈ ball c R) : ‖g z‖ < ‖(↑(4*B) : ℂ) - g z‖ := by
    have u : (g z).re < 2 * B := by
      unfold g
      rw [Complex.sub_re]
      linarith [hu z hz, (abs_le.mp ((Complex.abs_re_le_norm _).trans hc)).1]
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.normSq_apply,
      Complex.sub_re (↑(4*B)) (g z),Complex.sub_im (↑(4*B)) (g z),Complex.ofReal_re,Complex.ofReal_im]
    nlinarith [mul_lt_mul_of_pos_left u hb]
  have hn (z) (hz : z ∈ ball c R) : (↑(4*B) : ℂ) - g z ≠ 0 :=
    norm_pos_iff.mp ((norm_nonneg _).trans_lt (eq z hz))
  have hg : DifferentiableOn ℂ g (ball c R) := hd.sub_const _
  have hh : DifferentiableOn ℂ h (ball c R) :=
    hg.div ((differentiableOn_const _).sub hg) hn
  have hc' : h c = 0 := by simp [h,g]
  unfold h at hc'
  have hm : MapsTo h (ball c R) (ball (h c) 1) := by
    intro z hz
    unfold h
    rw [mem_ball,hc',dist_zero_right,norm_div,div_lt_one (norm_pos_iff.mpr (hn z hz))]
    exact eq z hz
  have hR' := hr.trans hR
  have a := Complex.dist_le_div_mul_dist_of_mapsTo_ball hh hm
    (show y ∈ ball c R from hy.trans_lt hR)
  have e := hn y (hy.trans_lt hR)
  unfold h at a
  rw [hc',dist_zero_right,norm_div,one_div,inv_mul_eq_div,
    div_le_div_iff₀ (norm_pos_iff.mpr e) hR'] at a
  have z := a.trans (mul_le_mul hy (norm_sub_le _ _) (norm_nonneg _) hr.le)
  rw [Complex.norm_of_nonneg (by positivity : 0 ≤ 4*B)] at z
  have w : ‖g y‖ ≤ 4*r/(R-r)*B := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hR)]
    linarith
  rw [show f y = g y + f c by simp [g],add_mul,one_mul,add_comm B]
  exact (norm_add_le _ _).trans (add_le_add w hc)

def adjointExponent (η : ℝ) :=
  (log (1+η/4) - log (1/2)) / (log (1+η/2) - log (1/2))

theorem adjoint_three_circles (η A B : ℝ) (hη : 0 < η)
    (f : ℂ → ℂ) (c : ℂ) (hd : DifferentiableOn ℂ f (ball c (1+3*η/4)))
    (ha : ∀ y : ℂ, dist y c ≤ 1/2 → ‖f y‖ ≤ A)
    (hb : ∀ y : ℂ, dist y c ≤ 1+η/2 → ‖f y‖ ≤ B)
    (y : ℂ) (hy : dist y c ≤ 1+η/4) :
    ‖f y‖ ≤ A^(1-adjointExponent η) * B^(adjointExponent η) := by
  let r := 1+η/4
  let R := 1+η/2
  have hr : 0 < r := by unfold r; positivity
  have hR : r < R := by unfold r R; linarith
  have ht : 1/2 < r := by unfold r; linarith
  let p := fun z : ℂ => c + (y-c) / (r:ℂ) * Complex.exp z
  have hp (z : ℂ) : dist (p z) c ≤ exp z.re := by
    unfold p
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,norm_div,Complex.norm_exp,
      Complex.norm_of_nonneg hr.le,← dist_eq_norm]
    exact mul_le_of_le_one_left (exp_pos _).le ((div_le_one hr).mpr hy)
  let l := log (1/2)
  let u := log R
  have bound (z : ℂ) (h : z ∈ verticalClosedStrip l u) : dist (p z) c ≤ R :=
    (hp z).trans ((exp_le_exp.mpr h.2).trans_eq (exp_log (hr.trans hR)))
  have hcl : closure (verticalStrip l u) ⊆ verticalClosedStrip l u :=
    closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage Complex.continuous_re)
  have dp : Differentiable ℂ p := by unfold p; fun_prop
  have d : DiffContOnCl ℂ (f ∘ p) (verticalStrip l u) := by
    apply DifferentiableOn.diffContOnCl
    apply hd.comp dp.differentiableOn
    intro z hz
    exact (bound z (hcl hz)).trans_lt (by unfold R; linarith)
  have b : BddAbove ((norm ∘ (f ∘ p)) '' verticalClosedStrip l u) := by
    refine ⟨B,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hb _ (bound z hz)
  have hL : l < log r := log_lt_log (by norm_num) ht
  have hU : log r < u := log_lt_log hr hR
  have hz : (↑(log r) : ℂ) ∈ verticalClosedStrip l u := ⟨hL.le,hU.le⟩
  have v := norm_le_interp_of_mem_verticalClosedStrip' (hL.trans hU) hz d b
    (a := A) (b := B) (fun z h => ha _ ((hp z).trans_eq
      ((congrArg exp (show z.re = l from h)).trans (exp_log (by norm_num : (0:ℝ) < 1/2)))))
    (fun z h => hb _ ((hp z).trans_eq
      ((congrArg exp (show z.re = u from h)).trans (exp_log (hr.trans hR)))))
  have py : p (↑(log r)) = y := by
    unfold p
    rw [← Complex.ofReal_exp,exp_log hr,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
    abel
  rw [Function.comp_apply,py,Complex.ofReal_re] at v
  exact v

theorem adjoint_exponent_lt (η : ℝ) (hη : 0 < η) :
    0 < adjointExponent η ∧ adjointExponent η < 1 := by
  have a := log_lt_log (by norm_num : (0:ℝ) < 1/2) (show 1/2 < 1+η/4 by linarith)
  have b := log_lt_log (by positivity : (0:ℝ) < 1+η/4) (show 1+η/4 < 1+η/2 by linarith)
  unfold adjointExponent
  exact ⟨div_pos (sub_pos.mpr a) (sub_pos.mpr (a.trans b)),
    (div_lt_one (sub_pos.mpr (a.trans b))).mpr (by linarith)⟩

/-- The threshold is independent of center and logarithm. B can be
increased to dominate the Euler bound A. -/
theorem adjoint_log_subpower (η A B ε : ℝ) (hη : 0 < η) (hb : 0 < B)
    (hab : A ≤ B) (he : 0 < ε) :
    ∀ᶠ K : ℝ in atTop, ∀ (f : ℂ → ℂ) (c : ℂ),
    DifferentiableOn ℂ f (ball c (1+3*η/4)) →
    (∀ z ∈ ball c (1+3*η/4), (f z).re < B * log K) →
    (∀ y : ℂ, dist y c ≤ 1/2 → ‖f y‖ ≤ A) →
    ∀ y : ℂ, dist y c ≤ 1+η/4 → ‖Complex.exp (f y)‖ ≤ K^ε := by
  let r := 1+η/2
  let R := 1+3*η/4
  let b := adjointExponent η
  let D := (1 + 4*r/(R-r))*B
  let C := A^(1-b)*D^b
  have hR : r < R := by unfold r R; linarith
  have hD : 0 < D := by
    have : 0 < R-r := sub_pos.mpr hR
    unfold D
    have : 0 < r := by unfold r; positivity
    positivity
  have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr (adjoint_exponent_lt η hη).2)).comp
    tendsto_log_atTop).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const he, eventually_ge_atTop (exp 1)] with K hK hk
  intro f c hd hu ha y hy
  have hp := (exp_pos _).trans_le hk
  have hl : 1 ≤ log K := (le_log_iff_exp_le hp).mpr hk
  have hc := (ha c (by simp)).trans (hab.trans (le_mul_of_one_le_right hb.le hl))
  have houter := adjoint_borel f c R r (B*log K) (by unfold r; positivity) hR
    (mul_pos hb (by linarith)) hd hc hu
  have hcir := adjoint_three_circles η A (D * log K) hη f c hd ha
    (fun z hz => by rw [show D * log K = (1+4*r/(R-r))*(B*log K) from mul_assoc _ _ _]
                    exact houter z hz) y hy
  have hl' : 0 < log K := by linarith
  change C * log K ^ (-(1-b)) < ε at hK
  rw [show -(1-b) = b-1 by ring,rpow_sub hl',rpow_one,← mul_div_assoc,div_lt_iff₀ hl'] at hK
  rw [Complex.norm_exp,Real.rpow_def_of_pos hp,mul_comm (log K)]
  apply exp_le_exp.mpr
  refine ((Complex.re_le_norm _).trans hcir).trans ?_
  rw [Real.mul_rpow hD.le hl'.le,← mul_assoc]
  exact hK.le

end QuadraticTwists.Hilbert.Hecke
