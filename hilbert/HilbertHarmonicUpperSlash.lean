import HilbertHarmonicAxisHolomorphic
/-! §30, 7022–7035. The archimedean factor at arbitrary finite translates. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Set Complex
open scoped Classical Topology
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  finitePGLHaar_isHaar
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
local notation "G" => TraceGroup ℚ
local notation "Q" => TraceQuotient ℚ
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL ℚ))

theorem harmonic_real_section (z : ℂ) (hz : 0 < z.im) :
    ∃ u : RealMatˣ, u.val = !![z.im,z.re;0,1] ∧ realClass u = (harmonicAffine (z-I))⁻¹ := by
  let u : RealMatˣ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![z.im,z.re;0,1]
    (by simpa [Matrix.det_fin_two] using hz.ne')
  refine ⟨u,rfl,?_⟩
  rw [eq_inv_iff_mul_eq_one,harmonicAffine,dif_pos (by simpa using hz),← map_mul]
  apply (QuotientGroup.eq_one_iff (N:=realScalars) _).mpr
  refine ⟨Units.mk0 z.im hz.ne',?_⟩
  rw [Units.val_mul]
  change !![z.im,z.re;0,1] * harmonicAffineMat (z-I) = z.im • (1 : RealMat)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [harmonicAffineMat,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem harmonic_slash_factor (γ : RealMatˣ) (a b c d : ℝ)
    (mat : γ.val = !![a,b;c,d]) (det : a*d-b*c = 1) (z : ℂ) (hz : 0 < z.im) :
    let J := c*z+d
    let w := (a*z+b)/J
    J ≠ 0 ∧ w.im = z.im / ‖J‖^2 ∧ 0 < w.im ∧
      realClass γ * (harmonicAffine (z-I))⁻¹ =
        (harmonicAffine (w-I))⁻¹ * realClass (klRotation (-J.arg)) := by
  intro J w
  have ne : J ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    have hr := congrArg Complex.re h
    simp [J,hz.ne'] at hi hr
    rw [hi] at hr
    simp at hr
    simp [hi,hr] at det
  have im : w.im = z.im / ‖J‖^2 := by
    rw [show w = _ from (rfl : w = (a*z+b)/J),div_im,← sub_div,normSq_eq_norm_sq]
    congr 1
    simp [J]
    linear_combination z.im * det
  have pos : 0 < w.im := im.symm ▸ div_pos hz (pow_pos (norm_pos_iff.mpr ne) _)
  refine ⟨ne,im,pos,?_⟩
  obtain ⟨u,hu,eq⟩ := harmonic_real_section z hz
  have val : w * J = a*z+b := div_mul_cancel₀ _ ne
  have hi := congrArg Complex.im val
  have hr := congrArg Complex.re val
  simp [J] at hi hr
  let β := -J.arg
  let r : ℝˣ := Units.mk0 (w.im * ‖J‖) (mul_pos pos (norm_pos_iff.mpr ne)).ne'
  have ec : r.val * Real.cos β = w.im * (c*z.re+d) := by
    change w.im * ‖J‖ * Real.cos (-J.arg) = _
    rw [Real.cos_neg,mul_assoc,norm_mul_cos_arg]
    simp [J]
  have es : r.val * Real.sin β = -(w.im * (c*z.im)) := by
    change w.im * ‖J‖ * Real.sin (-J.arg) = _
    rw [Real.sin_neg,mul_neg,mul_assoc,norm_mul_sin_arg]
    simp [J]
  have hm : harmonicAffineMat (w-I) * (γ.val * u.val) = r.val • klRotationMat β := by
    rw [mat,hu]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [harmonicAffineMat,klRotationMat,Matrix.mul_apply,Fin.sum_univ_two,ec,es] <;>
      linarith
  rw [← eq,eq_inv_mul_iff_mul_eq,harmonicAffine,dif_pos (by simpa using pos),
    ← map_mul,← map_mul]
  symm
  apply (QuotientGroup.eq (s:=realScalars)).mpr
  refine ⟨r,?_⟩
  rw [Units.val_mul,Units.val_mul,Units.val_mul]
  change ((klRotation β)⁻¹).val * (harmonicAffineMat (w-I) * (γ.val * u.val)) = _
  rw [hm,Matrix.mul_smul,show klRotationMat β = (klRotation β).val from rfl,
    ← Units.val_mul,inv_mul_cancel,Units.val_one]

theorem harmonic_upper_slash (n : ℕ) (φ : Q → ℂ)
    (arch : harmonicArchPoint (fun _ => 2*n+1) φ) (u : FinitePGL ℚ)
    (γ : RealMatˣ) (a b c d : ℝ)
    (mat : γ.val = !![a,b;c,d]) (det : a*d-b*c = 1) (z : ℂ) (hz : 0 < z.im) :
    let J := c*z+d
    let w := (a*z+b)/J
    harmonicUpperAxis n (fun y => φ (quotientRight (diagonalPGL ℚ).range (u,1) y)) w =
      J^(2*n+2) * (((Real.sqrt z.im : ℂ)^(2*n+2))⁻¹ *
        φ (q ((u,fun _ => realClass γ) * harmonicRealLift (z-I)))) := by
  intro J w
  obtain ⟨_,im,_,factor⟩ := harmonic_slash_factor γ a b c d mat det z hz
  let j := Rat.infinitePlace
  have act : (u,fun _ => realClass γ) * harmonicRealLift (z-I) =
      harmonicRealLift (w-I) * (u,1) *
        (1,Pi.mulSingle j (realClass (klRotation (-J.arg)))) := by
    apply Prod.ext
    · simp [harmonicRealLift]
    funext i
    rw [Subsingleton.elim i j]
    simpa [harmonicRealLift] using factor
  have phase : J * exp ((↑(-J.arg) : ℂ)*I) = ‖J‖ := by
    rw [ofReal_neg,neg_mul,exp_neg,mul_inv_eq_iff_eq_mul₀ (exp_ne_zero _)]
    exact (norm_mul_exp_arg_mul_I J).symm
  have root : Real.sqrt w.im = Real.sqrt z.im / ‖J‖ := by
    rw [im,Real.sqrt_div hz.le,Real.sqrt_sq (norm_nonneg _)]
  unfold harmonicUpperAxis
  dsimp only
  rw [act,← quotientRight_project,(arch j _).1,quotientRight_project,root,ofReal_div]
  have scalar : ((Real.sqrt z.im : ℂ) / ‖J‖)⁻¹ =
      J * ((Real.sqrt z.im : ℂ)⁻¹ * exp (↑(-J.arg)*I)) := by
    rw [inv_div,← mul_assoc,mul_right_comm,phase,div_eq_mul_inv]
  simp only [show 2*n+1+1 = 2*n+2 by omega,← inv_pow,scalar,mul_pow,mul_assoc]

end QuadraticTwists.Hilbert.Hecke
