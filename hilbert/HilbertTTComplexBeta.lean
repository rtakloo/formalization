import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.RealDeriv

/-! §27, v1 lines 6037–6053. An entire polynomial primitive
evaluated along x ↦ cx/(1+cx) proves the complex beta substitution
for integral weights without a contour deformation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Set Filter
open scoped Topology
set_option maxHeartbeats 800000

theorem tt_poly_primitive (m n : ℕ) :
    ∃ P : ℂ → ℂ, ∀ z : ℂ, HasDerivAt P (z^m * (1-z)^n) z := by
  induction n generalizing m with
  | zero =>
    refine ⟨fun z => z^(m+1) / ↑(m+1:ℕ),fun z => ?_⟩
    convert (hasDerivAt_pow (m+1) z).div_const (↑(m+1:ℕ) : ℂ) using 1
    rw [Nat.add_sub_cancel,pow_zero,mul_one,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))]
  | succ n ih =>
    obtain ⟨P,hP⟩ := ih m
    obtain ⟨Q,hQ⟩ := ih (m+1)
    refine ⟨fun z => P z - Q z,fun z => ?_⟩
    convert (hP z).sub (hQ z) using 1
    ring

theorem tt_poly_beta (m : ℕ) (P : ℂ → ℂ)
    (hp : ∀ z : ℂ, HasDerivAt P (z^m * (1-z)^m) z) :
    Complex.betaIntegral (↑(m+1:ℕ)) (↑(m+1:ℕ)) = P 1 - P 0 := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => P ↑y) ((x:ℂ)^m * (1-x)^m) x :=
    (hp x).comp_ofReal
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun x _ => hd x) (Continuous.intervalIntegrable (by fun_prop) _ _)
  simpa [Complex.betaIntegral,Complex.cpow_natCast] using he

variable {c : ℂ}
theorem tt_ratio_lower (c : ℂ) (x : ℝ) :
    1 + c.re*x ≤ ‖1+c*x‖ := by
  simpa using Complex.re_le_norm (1+c*x)

theorem tt_ratio_ne (hc : 0 < c.re) {x : ℝ} (hx : 0 ≤ x) :
    1+c*x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (tt_ratio_lower c x))

theorem tt_ratio_int (hc : 0 < c.re) (m : ℕ) :
    IntegrableOn (fun x : ℝ => (x:ℂ)^m / (1+c*x)^(2*(m+1))) (Ioi 0) := by
  have hi := (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ => (1+t^2)⁻¹) 0 hc).mpr
    integrable_inv_one_add_sq.integrableOn
  refine (hi.const_mul (c.re⁻¹ ^ m)).mono' ?_ ?_
  · exact (by fun_prop : Measurable (fun x : ℝ => (x:ℂ)^m / (1+c*x)^(2*(m+1)))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0 < x at hx
  have hl := tt_ratio_lower c x
  have hn := norm_pos_iff.mpr (tt_ratio_ne hc hx.le)
  have hsq := pow_le_pow_left₀ (by positivity) hl 2
  have hb : x / ‖1+c*x‖^2 ≤ c.re⁻¹ := by
    rw [div_le_iff₀ (by positivity),← div_eq_inv_mul,le_div_iff₀ hc]
    nlinarith [mul_pos hc hx]
  rw [norm_div,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,
    pow_mul,pow_succ,← div_div,← div_pow]
  apply mul_le_mul (pow_le_pow_left₀ (by positivity) hb _) _ (by positivity) (by positivity)
  exact inv_anti₀ (by positivity) (by nlinarith [mul_pos hc hx])

def ttRatio (c x : ℂ) := c*x/(1+c*x)

theorem tt_ratio_limit (hc : 0 < c.re) :
    Tendsto (fun x : ℝ => ttRatio c x) atTop (𝓝 1) := by
  have hz : Tendsto (fun x : ℝ => ‖1+c*x‖) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop hc)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    exact le_trans (le_add_of_nonneg_left zero_le_one) (tt_ratio_lower c x)
  have he := tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp hz)
  have ht := (tendsto_const_nhds (x:=(1:ℂ))).sub he
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  have hn := tt_ratio_ne hc hx
  simp only [Function.comp_apply,ttRatio]
  field_simp

theorem tt_ratio_deriv (hc : 0 < c.re) (m : ℕ) (P : ℂ → ℂ)
    (hp : ∀ z : ℂ, HasDerivAt P (z^m * (1-z)^m) z) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y : ℝ => P (ttRatio c y))
      (c^(m+1) * ((x:ℂ)^m / (1+c*x)^(2*(m+1)))) x := by
  have hn := tt_ratio_ne hc hx
  have hf : HasDerivAt (fun y => c*y) c (x:ℂ) := by
    simpa using (hasDerivAt_id' (x:ℂ)).const_mul c
  have hd : HasDerivAt (ttRatio c) (c/(1+c*x)^2) (x:ℂ) := by
    convert hf.div (hf.const_add 1) hn using 1
    ring
  have hr : 1-ttRatio c x = 1/(1+c*x) := by
    rw [ttRatio]
    field_simp
  convert ((hp (ttRatio c x)).comp (x:ℂ) hd).comp_ofReal using 1
  rw [hr,ttRatio,mul_comm 2 (m+1),pow_mul,pow_succ (1+c*x),div_pow,div_pow,
    mul_pow,pow_succ c]
  field_simp
  ring

theorem tt_ratio_beta (hc : 0 < c.re) (m : ℕ) :
    c^(m+1) * (∫ x in Ioi (0:ℝ), (x:ℂ)^m / (1+c*x)^(2*(m+1))) =
      Complex.betaIntegral (↑(m+1:ℕ)) (↑(m+1:ℕ)) := by
  obtain ⟨P,hp⟩ := tt_poly_primitive m m
  have ht := (hp 1).continuousAt.tendsto.comp (tt_ratio_limit hc)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x hx => tt_ratio_deriv hc m P hp (mem_Ici.mp hx))
    ((tt_ratio_int hc m).const_mul _) ht
  rw [integral_const_mul] at he
  rw [tt_poly_beta m P hp]
  simpa [ttRatio] using he

theorem tt_complex_beta {a b : ℂ} (hab : 0 < (b/a).re) {h : ℕ} (hh : 2 ≤ h) :
    IntegrableOn (fun x : ℝ => (x:ℂ)^(h-1) / (a+b*x)^(2*h)) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), (x:ℂ)^(h-1) / (a+b*x)^(2*h)) =
      Complex.betaIntegral h h / (a*b)^h := by
  have ha : a ≠ 0 := by intro he; simp [he] at hab
  have hb : b ≠ 0 := by intro he; simp [he] at hab
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  have hf (x : ℝ) : (x:ℂ)^m / (a+b*x)^(2*(m+1)) =
      ((x:ℂ)^m / (1+b/a*x)^(2*(m+1))) / a^(2*(m+1)) := by
    rw [div_div,← mul_pow]
    have he : (1+b/a*x)*a = a+b*x := by field_simp
    rw [he]
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel,hf]
  refine ⟨(tt_ratio_int hab m).div_const _,?_⟩
  rw [integral_div,← tt_ratio_beta hab m,pow_mul]
  have he : (b/a)^(m+1) / (a*b)^(m+1) = 1 / (a^2)^(m+1) := by
    rw [← div_pow,show b/a / (a*b) = 1/a^2 by field_simp; ring,div_pow,one_pow]
  rw [mul_comm ((b/a)^(m+1)),mul_div_assoc,he,mul_one_div]

theorem tt_complex_beta_line {b t : ℝ} (hb : 0 < b) (ht : t ≠ 1) {h : ℕ} (hh : 2 ≤ h) :
    let a := Complex.I - b
    let d := (↑((1-t)/|1-t|):ℂ) * (t + Complex.I*b)
    0 < (d/a).re ∧
    IntegrableOn (fun x : ℝ => (x:ℂ)^(h-1) / (a+d*x)^(2*h)) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), (x:ℂ)^(h-1) / (a+d*x)^(2*h)) =
      Complex.betaIntegral h h / (a*d)^h := by
  intro a d
  have hn : 0 < |1-t| := abs_pos.mpr (sub_ne_zero.mpr ht.symm)
  have hr : (d/a).re = b * |1-t| / (1+b^2) := by
    unfold d a
    rw [Complex.div_re]
    simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,
      Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.normSq_apply]
    rcases lt_or_gt_of_ne ht with h|h
    · rw [abs_of_pos (sub_pos.mpr h)]
      have hs := sub_pos.mpr h
      field_simp
      ring
    rw [abs_of_neg (sub_neg.mpr h)]
    rw [div_neg,div_self (sub_neg.mpr h).ne]
    field_simp
    ring
  have hp : 0 < (d/a).re := by rw [hr]; positivity
  exact ⟨hp,tt_complex_beta hp hh⟩

end QuadraticTwists.Hilbert.Hecke
