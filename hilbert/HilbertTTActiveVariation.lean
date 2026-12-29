import HilbertTTLineProduct
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-! §27, v1 lines 6220–6239. Separate the two oscillations at
an active place. Control the variation by a bound on r times the
derivative on the closed dyadic ratio interval. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real Set Finset
open scoped ComplexConjugate
set_option maxHeartbeats 1400000

def ttActiveC (r : ℝ) := ttIntC (2*arctan (√r))
def ttActiveBase (h : ℕ) (r : ℝ) := 2 * ttBeta h (ttActiveC r)
def ttActiveAmp (h : ℕ) (b : Bool) (r : ℝ) :=
  if b then conj (ttActiveBase h r) else ttActiveBase h r
def ttActivePhase (h : ℕ) (b : Bool) (r : ℝ) :=
  Complex.exp ((↑((if b then 1 else -1) * (2*(h:ℝ)) * arctan (√r)) : ℂ) * Complex.I)

theorem tt_active_phase_norm (h : ℕ) (b : Bool) (r : ℝ) :
    ‖ttActivePhase h b r‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem tt_active_split {h : ℕ} (hh : 0 < h) {r : ℝ} (hr : 0 < r) :
    ttLinePair h (-r) =
      ttActivePhase h false r * ttActiveAmp h false r +
      ttActivePhase h true r * ttActiveAmp h true r := by
  have he : ttOriginalLine h (-r) = ttActivePhase h false r * ttActiveBase h r := by
    rw [ttOriginalLine,tt_interior_original_line h (neg_neg_of_pos hr),
      tt_interior_line_eq h hh (neg_neg_of_pos hr)]
    simp only [ttActivePhase,ttActiveBase,ttActiveC,ttInteriorAngle,neg_neg,Bool.false_eq_true,if_false]
    push_cast
    rw [show -(h:ℂ)*(2*(↑(arctan (√r)):ℂ)) = -1 * (2*h) * ↑(arctan (√r)) by ring]
    ring
  have hp : conj (ttActivePhase h false r) = ttActivePhase h true r := by
    simp only [ttActivePhase,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
      Bool.false_eq_true,if_false,if_true]
    congr 1
    push_cast
    ring
  rw [ttLinePair,he,map_mul,hp]
  rfl

theorem tt_active_c_norm {r : ℝ} (hr : 0 < r) :
    0 < (ttActiveC r).re ∧ ‖ttActiveC r‖ = 2 * √r / (1+r) ∧
    sin (2*arctan (√r)) = ‖ttActiveC r‖ := by
  obtain ⟨_,hs,hp⟩ := tt_interior_angle (neg_neg_of_pos hr)
  simp only [ttInteriorAngle,ttInteriorA,neg_neg,sub_neg_eq_add] at hs hp
  have hn : ‖ttActiveC r‖ = 2 * √r / (1+r) := by
    rw [ttActiveC,ttIntC,norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
      hs,abs_of_pos hp,← Complex.ofReal_neg,Complex.norm_exp_ofReal_mul_I,one_mul,mul_one]
  exact ⟨by rw [ttActiveC,tt_int_real,hs]; positivity,hn,hs.trans hn.symm⟩

theorem tt_active_c_deriv {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ ttActiveC r ∧ r * ‖deriv ttActiveC r‖ ≤ ‖ttActiveC r‖ := by
  let θ := fun x : ℝ => 2 * arctan (√x)
  let u := ‖ttActiveC r‖ / (2*r)
  have hu : 0 ≤ u := by unfold u; positivity
  have hd : HasDerivAt θ u r := by
    convert (((hasDerivAt_id' r).sqrt hr.ne').arctan.const_mul 2) using 1
    rw [Real.sq_sqrt hr.le]
    unfold u
    rw [(tt_active_c_norm hr).2.1]
    have hp := Real.sqrt_pos.mpr hr
    field_simp
    nlinarith [Real.sq_sqrt hr.le]
  have hd' := (hd.sin.ofReal_comp.const_mul Complex.I).mul
    ((hd.ofReal_comp.neg.mul_const Complex.I).cexp)
  refine ⟨hd'.differentiableAt,?_⟩
  have hd'' : deriv ttActiveC r = _ := hd'.deriv
  rw [hd'']
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hr.le).trans ?_
  simp only [norm_mul,norm_neg,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    ← Complex.ofReal_neg,Complex.norm_exp_ofReal_mul_I,one_mul,mul_one,abs_of_nonneg hu]
  calc
    _ ≤ r * (1*u + 1*u) := by
      gcongr
      · exact abs_cos_le_one _
      · exact abs_sin_le_one _
    _ = _ := by unfold u; field_simp; ring

theorem tt_active_base_deriv {h : ℕ} (hh : 0 < h) {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (ttActiveBase h) r ∧
    ‖ttActiveBase h r‖ + r * ‖deriv (ttActiveBase h) r‖ ≤
      4 * π / √((h:ℝ)*‖ttActiveC r‖) := by
  obtain ⟨hd,hc⟩ := tt_active_c_deriv hr
  have hz := (tt_active_c_norm hr).1
  have hb := (tt_beta_derivative h hh hz).2.differentiableAt.hasDerivAt
  have he : HasDerivAt (ttActiveBase h)
      (2 * (deriv (ttBeta h) (ttActiveC r) * deriv ttActiveC r)) r :=
    (hb.comp r hd.hasDerivAt).const_mul 2
  refine ⟨he.differentiableAt,?_⟩
  rw [he.deriv,ttActiveBase,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat]
  have hq := tt_beta_qamp h hh hz
  rw [norm_mul] at hq
  rw [div_eq_mul_inv] at hq ⊢
  linarith [mul_le_mul_of_nonneg_right hc (norm_nonneg (deriv (ttBeta h) (ttActiveC r)))]

theorem tt_active_ratio {U W z w : ℝ} (hu : 0 < U) (hw : 0 < W)
    (hz : U ≤ z ∧ z < 2*U) (hy : W ≤ w ∧ w < 2*W) :
    z/w ∈ Icc (U/W/2) (2*(U/W)) := by
  have hp := hw.trans_le hy.1
  constructor
  · rw [div_div,mul_comm W]
    exact div_le_div₀ (hu.le.trans hz.1) hz.1 hp hy.2.le
  rw [← mul_div_assoc]
  exact div_le_div₀ (by positivity) hz.2.le hw hy.1

theorem tt_active_geometry {U W r : ℝ} (hu : 0 < U) (hw : 0 < W)
    (hr : r ∈ Icc (U/W/2) (2*(U/W))) :
    √(min U W/max U W) ≤ 2*‖ttActiveC r‖ := by
  let ρ := min U W/max U W
  have hp : 0 < ρ := by unfold ρ; positivity
  have hr0 := (half_pos (div_pos hu hw)).trans_le hr.1
  have h1 : ρ ≤ U/W := div_le_div₀ hu.le (min_le_left _ _) hw (le_max_right _ _)
  have h2 : ρ ≤ W/U := div_le_div₀ hw.le (min_le_right _ _) hu (le_max_left _ _)
  have h3 : ρ*r ≤ 2 := by
    refine (mul_le_mul h2 hr.2 hr0.le (by positivity)).trans_eq ?_
    field_simp; ring
  have h4 : ρ ≤ 2*r := by linarith [hr.1]
  rw [(tt_active_c_norm hr0).2.1,← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt hp.le,mul_pow,mul_pow,Real.sq_sqrt hr0.le]
  change ρ * (1+r)^2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_right h3 hr0.le,
    mul_le_mul_of_nonneg_left (sq_nonneg (1-r)) hp.le]

def ttActiveScale (h : ℕ) (U W : ℝ) := 8*π / √(2*(h:ℝ)*√(min U W/max U W))

theorem tt_active_control {h : ℕ} (hh : 0 < h) {U W r : ℝ} (hu : 0 < U) (hw : 0 < W)
    (hr : r ∈ Icc (U/W/2) (2*(U/W))) :
    ‖ttActiveBase h r‖ + r * ‖deriv (ttActiveBase h) r‖ ≤ ttActiveScale h U W := by
  have hr0 := (half_pos (div_pos hu hw)).trans_le hr.1
  have hp := tt_active_geometry hu hw hr
  have hs : √(2*(h:ℝ)*√(min U W/max U W)) ≤ 2 * √((h:ℝ)*‖ttActiveC r‖) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) h)]
  refine (tt_active_base_deriv hh hr0).2.trans ?_
  have hn : 0 < ‖ttActiveC r‖ := by rw [(tt_active_c_norm hr0).2.1]; positivity
  unfold ttActiveScale
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hs Real.pi_pos.le]

theorem tt_active_variation {h : ℕ} (hh : 0 < h) {U W : ℝ} (hu : 0 < U) (hw : 0 < W)
    (b : Bool) (r : ℕ → ℝ) (n : ℕ) (hm : Monotone r)
    (hr : ∀ j ≤ n, r j ∈ Icc (U/W/2) (2*(U/W))) :
    ‖ttActiveAmp h b (r 0)‖ +
      (∑ j ∈ range n, ‖ttActiveAmp h b (r (j+1)) - ttActiveAmp h b (r j)‖) ≤
      4 * ttActiveScale h U W := by
  let l := U/W/2
  let M := ttActiveScale h U W
  have hl : 0 < l := half_pos (div_pos hu hw)
  have hp : 0 ≤ M := by unfold M ttActiveScale; positivity
  have hs := hr 0 (Nat.zero_le _)
  have hn : ‖ttActiveAmp h b (r 0)‖ ≤ M := by
    have ho := hl.trans_le hs.1
    have hb := (le_add_of_nonneg_right
      (mul_nonneg ho.le (norm_nonneg _))).trans (tt_active_control hh hu hw hs)
    cases b <;> simpa [ttActiveAmp] using hb
  have hd : ∀ x ∈ Icc l (2*(U/W)), DifferentiableAt ℝ (ttActiveBase h) x :=
    fun _ hx => (tt_active_base_deriv hh (hl.trans_le hx.1)).1
  have hB : ∀ x ∈ Icc l (2*(U/W)), ‖deriv (ttActiveBase h) x‖ ≤ M/l := by
    intro x hx
    rw [le_div_iff₀ hl,mul_comm]
    exact (mul_le_mul_of_nonneg_right hx.1 (norm_nonneg _)).trans
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (tt_active_control hh hu hw hx))
  have hsum : (∑ j ∈ range n, ‖ttActiveAmp h b (r (j+1)) - ttActiveAmp h b (r j)‖) ≤
      M/l * (r n-r 0) := by
    rw [← sum_range_sub r n, mul_sum]
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    have he := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le hd hB
      (hr j hj'.le) (hr (j+1) hj')
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hm (Nat.le_succ j)))] at he
    cases b
    · exact he
    · simpa only [ttActiveAmp,if_true,← map_sub,Complex.norm_conj] using he
  have hwid : r n-r 0 ≤ 3*l := by unfold l; linarith [(hr n le_rfl).2,hs.1]
  have he := mul_le_mul_of_nonneg_left hwid (div_nonneg hp hl.le)
  rw [show M/l * (3*l) = 3*M by field_simp; ring] at he
  change _ ≤ 4*M
  linarith

end QuadraticTwists.Hilbert.Hecke
