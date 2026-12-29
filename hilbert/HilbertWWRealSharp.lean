import HilbertWWRealMass

/-! §25. Recover the weight-dependent small-determinant exponent
by comparison with weight four, retaining an absolute constant. -/
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Real

theorem denom_one (r x y : ℝ) : 1 ≤ ‖denom r x y‖ := by
  have ha : 0 < 1+x^2 := by positivity
  have hb : 1+x^2 ≤ 1+x^2+r^2 := by nlinarith
  have h : 1 ≤ ‖denom r x y‖^2 := by
    rw [complete_square]
    refine one_le_mul_of_one_le_of_one_le ?_ (by nlinarith)
    rw [le_div_iff₀ ha,one_mul]
    nlinarith
  nlinarith [norm_nonneg (denom r x y)]

theorem real_mass_sharp {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 4 ≤ k) :
    (∫ z, ‖rawWW k r z‖) ≤ π^2 * min (r^k) r := by
  rw [mul_min_of_nonneg _ _ (sq_nonneg π)]
  refine le_min ?_ ((real_mass hr hk).2.trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg π)))
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨hi,he⟩ := real_mass hr (le_refl 4)
  have h (z : ℝ × ℝ) : ‖rawWW (4+d) r z‖ ≤ r^d * ‖rawWW 4 r z‖ := by
    simp only [rawWW,norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hr,char_norm,one_mul]
    rw [pow_add,pow_add,mul_comm (r^4),mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (by positivity)
    exact one_div_le_one_div_of_le (by have := denom_one r z.1 z.2; positivity)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (denom_one _ _ _)))
  refine (integral_mono (real_mass hr hk).1.norm (hi.norm.const_mul _) h).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
    (min_le_left _ _) (sq_nonneg π))) (by positivity : 0 ≤ r^d)).trans_eq ?_
  rw [pow_add]
  ring

noncomputable def archTest (n : ℕ) (t : ℝ) (z : ℝ × ℝ) :=
  rawWW (n+1) (1/√t) z / realDiagonal n

noncomputable def archLoss (n : ℕ) := π^2 / ‖realDiagonal n‖

theorem arch_test {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 3 ≤ n) :
    Integrable (archTest n t) ∧
    (∫ z, archTest n t z) = realFactor n (1/√t) ∧
    √t * (∫ z, ‖archTest n t z‖) ≤ archLoss n * min 1 (t^(-3/2:ℝ)) := by
  obtain ⟨hi,h⟩ := real_mass (by positivity : 0 < 1/√t) (show 4 ≤ n+1 by omega)
  refine ⟨hi.div_const _,?_,?_⟩
  · unfold archTest
    rw [integral_div]
    refine (congrArg (fun w => w / realDiagonal n) (integral_prod _ hi)).trans ?_
    dsimp only
    unfold rawWW denom
    simp_rw [integral_const_mul]
    unfold realFactor orbital
    ring
  · simp only [archTest,norm_div,integral_div]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (norm_nonneg _))
      (sqrt_nonneg t)).trans_eq ?_
    rw [← mass_weight ht,archLoss]
    ring

end QuadraticTwists.Hilbert.Hecke
