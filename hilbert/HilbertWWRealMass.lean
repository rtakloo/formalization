import HilbertWWMajorant

/-! §25 WW09. Lebesgue integrability on the real plane before any
oscillatory cancellation. The order of coordinates is (outer,inner). -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Real

theorem real_mass {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 4 ≤ k) :
    Integrable (rawWW k r) ∧
    (∫ z, ‖rawWW k r z‖) ≤ π^2 * min (r^4) r := by
  let s := √(1+r^2)
  have hs : 0 < s := by unfold s; positivity
  have hs2 : s^2 = 1+r^2 := sq_sqrt (by positivity)
  let g := fun x => ∫ y, ‖rawWW k r (x,y)‖
  obtain ⟨hi,he⟩ := cauchy_mass (inv_pos.mpr hs) 0
  have h (x : ℝ) : g x ≤ (r^4/s^3*π) * density s⁻¹ 0 x := by
    refine (inner_mass hr hk x).2.trans ?_
    have e : 1+x^2+r^2 = s^2+x^2 := by rw [hs2]; ring
    rw [e]
    rw [show r^4/(s^2+x^2)^2*π = r^4*π*(1/(s^2+x^2)^2) by ring]
    exact (mul_le_mul_of_nonneg_left (outer_bound hs x)
      (by positivity : 0 ≤ r^4*π)).trans_eq (by ring)
  have hg : Integrable g := (hi.const_mul (r^4/s^3*π)).mono'
    ((raw_cont hr hk).norm.aestronglyMeasurable.integral_prod_right')
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by exact integral_nonneg fun _ => norm_nonneg _ : 0 ≤ g x)]
      exact h x)
  have hf : Integrable (rawWW k r) :=
    (integrable_prod_iff (raw_cont hr hk).aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall (fun x => (inner_mass hr hk x).1),hg⟩
  refine ⟨hf,?_⟩
  refine (integral_prod _ hf.norm).le.trans ?_
  refine (integral_mono hg (hi.const_mul _) h).trans ?_
  rw [integral_const_mul,he,show r^4/s^3*π*π = π^2*(r^4/s^3) by ring]
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (sq_nonneg π)
  · exact div_le_self (by positivity) (one_le_pow₀ (by nlinarith : 1 ≤ s))
  · rw [div_le_iff₀ (by positivity),pow_succ, mul_comm r]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le (by nlinarith : r ≤ s) 3) hr.le

theorem mass_weight {t : ℝ} (ht : 0 < t) :
    √t * min ((1/√t)^4) (1/√t) = min 1 (t^(-3/2:ℝ)) := by
  have h := sqrt_pos.mpr ht
  rw [mul_min_of_nonneg _ _ h.le,mul_one_div_cancel h.ne',min_comm,
    show (-3/2:ℝ) = -(1/2*(↑(3:ℕ):ℝ)) by norm_num,rpow_neg ht.le,
    rpow_mul_natCast ht.le,← sqrt_eq_rpow]
  congr 1
  field_simp
  ring

end QuadraticTwists.Hilbert.Hecke
