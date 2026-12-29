import HilbertTTInteriorHolomorphic
import HilbertTTRealAmplitude
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! §27, v1 lines 6058–6080, 6175–6183. Evaluate the negative-t
line with θ = 2 arctan √(-t). Include both signs of b before
applying the real box estimate. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real MeasureTheory
open scoped ComplexConjugate
set_option maxHeartbeats 1000000

def ttInteriorA (t : ℝ) := 2*√(-t)/(1-t)
def ttInteriorAngle (t : ℝ) := 2*arctan (√(-t))

def ttInteriorLine (h : ℕ) (t : ℝ) : ℂ :=
  ∫ s : ℝ, (((↑((1+t)/(1-t)) : ℂ) + Complex.I * ttInteriorA t * (cosh s:ℂ))^h)⁻¹

def ttInteriorPair (h : ℕ) (t : ℝ) : ℂ :=
  let r := (↑((1-t)/|1-t|) : ℂ)^h * ttInteriorLine h t
  r + conj r

theorem tt_int_parameter {z y : ℝ} (hn : 0 < z*y) (ha : 0 < z+y) :
    -z/y < 0 ∧ ttInteriorA (-z/y) = 2*√|z*y|/(z+y) := by
  have hy : 0 < y := by
    rcases mul_pos_iff.mp hn with hp|hp
    · exact hp.2
    linarith [hp.1,hp.2]
  have hz := pos_of_mul_pos_left hn hy.le
  have ht : -z/y < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hz) hy
  have h1 : 1- -z/y = (z+y)/y := by field_simp; ring
  refine ⟨ht,?_⟩
  rw [ttInteriorA,h1,div_div_eq_mul_div]
  have he : √(-(-z/y))*y = √|z*y| := by
    conv_lhs => rhs; rw [← Real.sqrt_sq hy.le]
    rw [← Real.sqrt_mul (neg_nonneg.mpr ht.le),abs_of_pos hn]
    congr 1
    field_simp
    ring
  rw [mul_assoc,he]

theorem tt_interior_angle {t : ℝ} (ht : t < 0) :
    cos (ttInteriorAngle t) = (1+t)/(1-t) ∧
    sin (ttInteriorAngle t) = ttInteriorA t ∧ 0 < ttInteriorA t := by
  have hn : 0 < -t := neg_pos.mpr ht
  have hd : 0 < 1-t := by linarith
  unfold ttInteriorAngle ttInteriorA
  refine ⟨?_,?_,by positivity⟩
  · rw [cos_two_mul,cos_arctan,Real.sq_sqrt hn.le,div_pow,Real.sq_sqrt (by linarith),← sub_eq_add_neg]
    field_simp
    ring
  rw [sin_two_mul,sin_arctan,cos_arctan,Real.sq_sqrt hn.le,← sub_eq_add_neg,
    ← mul_div_assoc 2,div_mul_div_comm,mul_one,Real.mul_self_sqrt hd.le]

theorem tt_interior_line_eq (h : ℕ) (hh : 0 < h) {t : ℝ} (ht : t < 0) :
    let θ := ttInteriorAngle t
    ttInteriorLine h t = 2 * Complex.exp (-(h:ℂ) * θ * Complex.I) * ttBeta h (ttIntC θ) := by
  obtain ⟨hc,hs,hp⟩ := tt_interior_angle ht
  have he := tt_interior_integral hh (hs.symm ▸ hp : 0 < sin (ttInteriorAngle t))
  rw [hc,hs] at he
  exact he

theorem tt_interior_pair_bound (h : ℕ) (hh : 2 ≤ h) {t : ℝ} (ht : t < 0) :
    2*(h:ℝ)*ttInteriorA t*‖ttInteriorPair h t‖^2 ≤ 32*π^2 := by
  obtain ⟨_,hs,ha⟩ := tt_interior_angle ht
  have h0 : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
  let θ := ttInteriorAngle t
  have hc : 0 < (ttIntC θ).re := by rw [tt_int_real,hs]; positivity
  have hn : ‖ttIntC θ‖ = ttInteriorA t := by
    rw [ttIntC,norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
      hs,abs_of_pos ha,← Complex.ofReal_neg,Complex.norm_exp_ofReal_mul_I,one_mul,mul_one]
  have hb := tt_beta_amplitude h (by omega) hc
  rw [hn] at hb
  have he : ‖Complex.exp (-(h:ℂ)*θ*Complex.I)‖ = 1 := by
    simpa using Complex.norm_exp_ofReal_mul_I (-(h:ℝ)*θ)
  have hR : ‖ttInteriorPair h t‖ ≤ 2 * (2 * ‖ttBeta h (ttIntC θ)‖) := by
    have hd : 0 < 1-t := by linarith
    unfold ttInteriorPair
    dsimp only
    rw [abs_of_pos hd,div_self hd.ne',Complex.ofReal_one,one_pow,one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_conj,← two_mul,tt_interior_line_eq h (by omega) ht]
    rw [norm_mul,norm_mul,Complex.norm_ofNat,he,mul_one]
  have hl := hR.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (by norm_num)) (by norm_num))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hl 2)
    (by positivity : 0 ≤ 2*(h:ℝ)*ttInteriorA t)).trans_eq ?_
  simp only [mul_pow,div_pow,Real.sq_sqrt (mul_pos h0 ha).le]
  field_simp
  ring

theorem tt_interior_box (z y U V P H : ℝ) (h : ℕ) (hh : 2 ≤ h) (hn : 0 < z*y)
    (hp : 0 < P) (hH : 1 ≤ H) (ha : 0 < z+y) (hu : z+y ≤ H*P)
    (hz : 0 < U) (hy : 0 < V) (hU : U ≤ |z|) (hV : V ≤ |y|)
    (hl : P ≤ 4*H*max U V) :
    let D := max 1 (max U V/P)
    let ρ := min U V/max U V
    ‖ttInteriorPair h (-z/y)‖^4*(2*(h:ℝ))^2*ρ*D^8 ≤ (2*H^2)^2*(2*H)^6*(32*π^2)^2 := by
  obtain ⟨ht,he⟩ := tt_int_parameter hn ha
  have h0 : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
  refine tt_real_amplitude z y U V P H _ _ _ hp hH ha hu hz hy hU hV hl (by positivity) ?_ ?_
  · rw [← he]
    exact tt_interior_pair_bound h hh ht
  intro hneg; linarith

theorem tt_interior_original_line (h : ℕ) {t : ℝ} (ht : t < 0) :
    (∫ s : ℝ, let b := √|t| * exp s
      ((↑(1-t):ℂ) / (↑(1+t) + Complex.I * (↑(b-t/b) : ℂ)))^h) = ttInteriorLine h t := by
  have hd : 0 < 1-t := by linarith
  have hp := Real.sqrt_pos.mpr (neg_pos.mpr ht)
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro s
  have hb : √|t| * exp s - t / (√|t| * exp s) = 2 * √(-t) * cosh s := by
    rw [abs_of_neg ht,cosh_eq,exp_neg]
    field_simp
    linear_combination -2 * exp s * Real.sq_sqrt (neg_nonneg.mpr ht.le)
  dsimp only
  rw [hb,ttInteriorA,Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_mul,
    ← inv_pow,← inv_div]
  congr 2
  push_cast
  ring

end QuadraticTwists.Hilbert.Hecke
