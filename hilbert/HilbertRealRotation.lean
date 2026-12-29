import HilbertRealCoefficient

/-! §24. With kθ = [cos θ, sin θ; −sin θ, cos θ] the coefficient
has character exp(ikθ), and the projector has the conjugate phase.
This recovers the vector character of Knightly–Li, Proposition 3.1. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Complex
open scoped ComplexConjugate InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel

def klRotationMat (θ : ℝ) : RealMat := !![Real.cos θ,Real.sin θ;-Real.sin θ,Real.cos θ]

theorem klRotation_det (θ : ℝ) : (klRotationMat θ).det = 1 := by
  simp [klRotationMat,Matrix.det_fin_two,← sq,Real.cos_sq_add_sin_sq]

def klRotation (θ : ℝ) : RealMatˣ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (klRotationMat θ)
    (by rw [klRotation_det]; exact one_ne_zero)

theorem klRotation_den (θ : ℝ) :
    realDen (klRotation θ).val = 2*I*exp (θ*I) := by
  change realDen (klRotationMat θ) = _
  simp [realDen,klRotationMat,exp_mul_I]
  linear_combination -2 * sin (θ:ℂ) * I_sq

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {μ : Measure RealPGL} {n : ℕ} {ρ : RealPGL → X ≃ₗᵢ[ℂ] X} {v : X}

theorem lowest_rotation (H : LowestInput μ n ρ v) (θ : ℝ) :
    lowestCoeff ρ v (realClass (klRotation θ)) = exp (θ*I)^(n+1) := by
  have hd : (klRotation θ).val.det = 1 := klRotation_det θ
  have he : (-2*I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
  rw [H.pos _ (hd.symm ▸ zero_lt_one),hd,ofReal_one,one_pow,one_mul,klRotation_den,
    map_mul,map_mul,conj_I,map_ofNat,mul_neg,← neg_mul,mul_pow (-2*I:ℂ),
    ← Complex.inv_eq_conj (norm_exp_ofReal_mul_I θ),inv_pow]
  rw [div_mul_eq_div_div,div_self (pow_ne_zero _ he),div_inv_eq_mul,one_mul]

theorem lowest_rotation_vector (H : LowestInput μ n ρ v) (θ : ℝ) :
    ρ (realClass (klRotation θ)) v = exp (θ*I)^(n+1) • v := by
  let y := ρ (realClass (klRotation θ)) v
  let a := exp (θ*I)^(n+1)
  have ha : ‖a‖ = 1 := by simp [a,norm_exp_ofReal_mul_I]
  have hy : ‖y‖ = 1 := by simp [y,H.unit]
  have he : ⟪a • v,y⟫_ℂ = 1 := by
    rw [inner_smul_left,show ⟪v,y⟫_ℂ = a from lowest_rotation H θ,Complex.conj_mul',ha]
    simp
  change y = a • v
  symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq (𝕜:=ℂ),he,norm_smul,ha,H.unit,hy]
  norm_num

theorem projector_rotation (H : LowestInput μ n ρ v) (θ : ℝ) :
    realTestPGL n H.even (realClass (klRotation θ)) =
      (realDegree n:ℂ) * exp (-((n+1:ℕ):ℂ) * (θ*I)) := by
  rw [lowest_projector H,lowest_rotation H θ,neg_mul,exp_neg,exp_nat_mul,map_pow,
    ← Complex.inv_eq_conj (norm_exp_ofReal_mul_I θ),inv_pow]

end QuadraticTwists.Hilbert.Hecke
