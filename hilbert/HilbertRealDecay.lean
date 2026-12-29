import HilbertRealQuotient

/-! §24, Hexagon v1 lines 5475–5487 and 5522–5527. Compare the
actual real discrete series projector to inverse powers of the
normalized Frobenius norm. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Topology Complex

def realDegree (n : ℕ) := (n:ℝ)/(4*Real.pi)

def realDen (M : RealMat) := -(M 0 1:ℂ) + M 1 0 + I * ((M 0 0:ℂ) + M 1 1)

theorem frob_det (M : RealMat) : 2 * |M.det| ≤ frobSq M := by
  rw [Matrix.det_fin_two, frobSq]
  cases le_total 0 (M 0 0 * M 1 1 - M 0 1 * M 1 0) with
  | inl h =>
    rw [abs_of_nonneg h]
    nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 0 1 + M 1 0)]
  | inr h =>
    rw [abs_of_nonpos h]
    nlinarith [sq_nonneg (M 0 0 + M 1 1), sq_nonneg (M 0 1 - M 1 0)]

theorem realDen_sq (M : RealMat) : ‖realDen M‖^2 = frobSq M + 2*M.det := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [realDen,frobSq,Matrix.det_fin_two]
  ring

theorem height_pos (g : RealPGL) : 0 < realHeight g := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective g
  have hd := abs_pos.mpr (real_det_ne a)
  exact div_pos (Real.sqrt_pos.mpr (lt_of_lt_of_le (by linarith) (frob_det a.val)))
    (Real.sqrt_pos.mpr hd)

theorem den_compare {M : RealMat} (hd : 0 < M.det) :
    0 < Real.sqrt (frobSq M) ∧ Real.sqrt (frobSq M) ≤ ‖realDen M‖ ∧
      ‖realDen M‖ ≤ 2 * Real.sqrt (frobSq M) := by
  have h := frob_det M
  rw [abs_of_pos hd] at h
  have hp : 0 < frobSq M := by linarith
  have hs := Real.sq_sqrt hp.le
  have hr := Real.sqrt_pos.mpr hp
  have he := realDen_sq M
  exact ⟨hr, by nlinarith [norm_nonneg (realDen M)], by nlinarith⟩

theorem projector_norm (n : ℕ) {M : RealMat} (hd : 0 < M.det) :
    ‖realProjector n M‖ = realDegree n * (2 * Real.sqrt M.det / ‖realDen M‖)^(n+1) := by
  rw [realProjector,if_pos hd]
  simp only [realDen,realDegree,norm_div,norm_mul,norm_pow,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg Real.pi_pos.le,
    abs_of_nonneg (Real.sqrt_nonneg _),Complex.norm_natCast,mul_one,div_pow,mul_pow]
  norm_num
  ring

theorem projector_compare (n : ℕ) {M : RealMat} (hd : 0 < M.det) :
    realDegree n * (matHeight M)⁻¹^(n+1) ≤ ‖realProjector n M‖ ∧
    ‖realProjector n M‖ ≤ realDegree n * 2^(n+1) * (matHeight M)⁻¹^(n+1) := by
  obtain ⟨hp,ha,hb⟩ := den_compare hd
  have hr : 0 < ‖realDen M‖ := hp.trans_le ha
  have hs := Real.sqrt_pos.mpr hd
  have hn : 0 ≤ realDegree n := by unfold realDegree; positivity
  rw [projector_norm n hd, matHeight, abs_of_pos hd, inv_div, mul_assoc,
    ← mul_pow, ← mul_div_assoc]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hn
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ hp hr]
    nlinarith [mul_le_mul_of_nonneg_left hb hs.le]
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (by positivity) hp ha) _) hn

def realFlip : RealMatˣ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(-1:ℝ),0;0,1] (by norm_num [Matrix.det_fin_two])

theorem flip_det (g : RealMatˣ) : (realFlip * g).val.det = -g.val.det := by
  rw [Units.val_mul, Matrix.det_mul]
  have h : realFlip.val.det = -1 := by
    change (!![(-1:ℝ),0;0,1]).det = -1
    norm_num [Matrix.det_fin_two]
  rw [h,neg_one_mul]

theorem flip_height (g : RealMatˣ) : matHeight (realFlip * g).val = matHeight g.val := by
  rw [matHeight,flip_det,abs_neg,Units.val_mul]
  have he : frobSq (realFlip.val * g.val) = frobSq g.val := by
    change frobSq (!![(-1:ℝ),0;0,1] * g.val) = _
    simp [frobSq,Matrix.mul_apply,Fin.sum_univ_two]
  rw [he]; rfl

theorem real_decay_upper (n : ℕ) (even : Even (n+1)) (x : RealPGL) :
    ‖realTestPGL n even x‖ ≤ realDegree n * 2^(n+1) * (realHeight x)⁻¹^(n+1) := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  change ‖realProjector n g.val‖ ≤ realDegree n * 2^(n+1) * (matHeight g.val)⁻¹^(n+1)
  by_cases hd : 0 < g.val.det
  · exact (projector_compare n hd).2
  rw [realProjector, if_neg hd, norm_zero]
  unfold realDegree matHeight
  positivity

theorem real_decay_lower (n : ℕ) (even : Even (n+1)) (x : RealPGL) :
    realDegree n * (realHeight x)⁻¹^(n+1) ≤
      ‖realTestPGL n even x‖ + ‖realTestPGL n even (realClass realFlip * x)‖ := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  change realDegree n * (matHeight g.val)⁻¹^(n+1) ≤
    ‖realProjector n g.val‖ + ‖realProjector n (realFlip * g).val‖
  rcases lt_or_gt_of_ne (real_det_ne g) with hd | hd
  · have hp : 0 < (realFlip * g).val.det := by rw [flip_det]; linarith
    rw [← flip_height g]
    exact (projector_compare n hp).1.trans (le_add_of_nonneg_left (norm_nonneg _))
  exact (projector_compare n hd).1.trans (le_add_of_nonneg_right (norm_nonneg _))

end QuadraticTwists.Hilbert.Hecke
