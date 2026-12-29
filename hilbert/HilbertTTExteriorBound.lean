import HilbertTTExteriorIntegral
import HilbertTTExteriorShift
import HilbertTTRealAmplitude
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! §27, v1 lines 6051–6094 and 6175–6183. Restore the factor
sgn(1-t)^h and add the conjugate from the second sign of b.
The evaluation starts with the one-dimensional real integrals. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real MeasureTheory
open scoped ComplexConjugate
set_option maxHeartbeats 1400000

def ttExteriorA (t : ℝ) := 2*√t / |1-t|

def ttExteriorLine (h : ℕ) (t : ℝ) : ℂ :=
  ∫ s : ℝ, (((↑((1+t)/|1-t|) : ℂ) + Complex.I * ttExteriorA t * (sinh s:ℂ))^h)⁻¹

def ttExteriorPair (h : ℕ) (t : ℝ) : ℂ :=
  let r := (↑((1-t)/|1-t|) : ℂ)^h * ttExteriorLine h t
  r + conj r

theorem tt_ext_parameter {z y : ℝ} (hn : z*y < 0) (ha : 0 < z+y) :
    0 < -z/y ∧ -z/y ≠ 1 ∧ ttExteriorA (-z/y) = 2*√|z*y|/(z+y) := by
  have hy : y ≠ 0 := right_ne_zero_of_mul hn.ne
  have ht : 0 < -z/y := by
    rw [div_eq_mul_inv,← mul_div_cancel_right₀ (-z) hy,div_eq_mul_inv, mul_assoc]
    exact mul_pos (by linarith : 0 < -z*y) (by rw [← sq]; exact sq_pos_of_ne_zero (inv_ne_zero hy))
  have h1 : 1- -z/y = (z+y)/y := by field_simp; ring
  have hd := div_ne_zero ha.ne' hy
  refine ⟨ht,fun he => hd (by rw [← h1,he,sub_self]),?_⟩
  rw [ttExteriorA,h1,abs_div,abs_of_pos ha,div_div_eq_mul_div]
  have h : √(-z/y)*|y| = √|z*y| := by
    rw [← Real.sqrt_sq_eq_abs y,← Real.sqrt_mul ht.le,abs_of_neg hn]
    congr 1
    field_simp; ring
  rw [mul_assoc,h]

theorem tt_exterior_line_eq (h : ℕ) (hh : 1 ≤ h) {t : ℝ} (ht : 0 < t) (hn : t ≠ 1) :
    ttExteriorLine h t = ↑(∫ s, ttExterior h (arsinh (ttExteriorA t)) s) := by
  have hd : 0 < |1-t| := abs_pos.mpr (sub_ne_zero.mpr hn.symm)
  have hp : 0 < ttExteriorA t := by unfold ttExteriorA; positivity
  have he : cosh (arsinh (ttExteriorA t)) = (1+t)/|1-t| := by
    apply (sq_eq_sq₀ (Real.cosh_pos _).le (by positivity)).mp
    rw [Real.cosh_sq',Real.sinh_arsinh,ttExteriorA,div_pow,div_pow,mul_pow,
      Real.sq_sqrt ht.le]
    field_simp
    have hd0 := sub_ne_zero.mpr hn.symm
    field_simp
    ring
  have hs := tt_ext_shift hp (Real.sinh_arsinh (ttExteriorA t)).symm hh
  rw [he] at hs
  unfold ttExteriorLine ttExterior
  simp only [he,Real.sinh_arsinh]
  exact hs

theorem tt_exterior_pair_bound (h : ℕ) (hh : 2 ≤ h) {t : ℝ} (ht : 0 < t) (hn : t ≠ 1) :
    let θ := arsinh (ttExteriorA t)
    2*(h:ℝ)*ttExteriorA t*‖ttExteriorPair h t‖^2*(exp θ)^3 ≤ 32*π^2 := by
  intro θ
  have hd : 0 < |1-t| := abs_pos.mpr (sub_ne_zero.mpr hn.symm)
  have ha : 0 < ttExteriorA t := by unfold ttExteriorA; positivity
  have hp : 0 < θ := arsinh_pos_iff.mpr ha
  have he : sinh θ = ttExteriorA t := sinh_arsinh _
  have h2 : 2 ≤ (h:ℝ) := by exact_mod_cast hh
  have h0 : 0 < (h:ℝ) := by linarith
  have hsign : ‖(↑((1-t)/|1-t|):ℂ)‖ = 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_abs,div_self hd.ne']
  have hR : ‖ttExteriorPair h t‖ ≤ 2 * |∫ s, ttExterior h θ s| := by
    unfold ttExteriorPair
    dsimp only
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_conj,norm_mul,norm_pow,hsign,one_pow,one_mul,
      tt_exterior_line_eq h (by omega) ht hn,Complex.norm_real,Real.norm_eq_abs,two_mul]
  have hb := tt_exterior_bound h (by omega) hp
  rw [he] at hb
  have hu := hR.trans (mul_le_mul_of_nonneg_left hb (by norm_num))
  have hx : exp (-((h:ℝ)-1/2)*θ)^2 * exp θ^3 ≤ 1 := by
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_one_iff]
    push_cast
    nlinarith
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hu 2) (by positivity : 0 ≤ 2*(h:ℝ)*ttExteriorA t))
      (by positivity : 0 ≤ exp θ^3)).trans ?_
  calc
    _ = 32*π^2 * (exp (-((h:ℝ)-1/2)*θ)^2 * exp θ^3) := by
      simp only [mul_pow,div_pow,Real.sq_sqrt (mul_pos h0 ha).le]
      field_simp
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hx

theorem tt_exterior_box (z y U V P H : ℝ) (h : ℕ) (hh : 2 ≤ h) (hn : z*y < 0)
    (hp : 0 < P) (hH : 1 ≤ H) (ha : 0 < z+y) (hu : z+y ≤ H*P)
    (hz : 0 < U) (hy : 0 < V) (hU : U ≤ |z|) (hV : V ≤ |y|)
    (hl : P ≤ 4*H*max U V) :
    let D := max 1 (max U V/P)
    let ρ := min U V/max U V
    ‖ttExteriorPair h (-z/y)‖^4*(2*(h:ℝ))^2*ρ*D^8 ≤ (2*H^2)^2*(2*H)^6*(32*π^2)^2 := by
  obtain ⟨ht,ht1,he⟩ := tt_ext_parameter hn ha
  have hb := tt_exterior_pair_bound h hh ht ht1
  let θ := arsinh (ttExteriorA (-z/y))
  have hθ : sinh θ = ttExteriorA (-z/y) := sinh_arsinh _
  have hd : 0 < |1- -z/y| := abs_pos.mpr (sub_ne_zero.mpr ht1.symm)
  have hA : 0 < ttExteriorA (-z/y) := by unfold ttExteriorA; positivity
  have h0 : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
  refine tt_real_amplitude z y U V P H _ _ _ hp hH ha hu hz hy hU hV hl (by positivity) ?_ ?_
  · rw [← he]
    exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀
      (Real.one_le_exp_iff.mpr (arsinh_pos_iff.mpr hA).le))).trans hb
  · intro _
    exact ⟨θ,hθ.trans he,by rw [hθ]; exact hb⟩

end QuadraticTwists.Hilbert.Hecke
