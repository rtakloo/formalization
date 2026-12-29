import HilbertExceptionalMatch

/-! §23. The torus scalar B(f) and the value at the identity.
The Kirillov dilation law is Schmidt §2.4 (48) in the same
trace-character model as HilbertKirillovLine. The measure on the
whole field is used with all torus integrands extended by zero. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Matrix MeasureTheory
open scoped Classical ComplexConjugate
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "μv" => localHaar w.maximalIdeal
attribute [local instance] localMeas localBorel localProper hHaar

theorem rep_one (P : LocalPlancherel) (σ : P.Ω) (v : P.X σ) :
    P.ρ σ 1 v = v := by
  apply (P.ρ σ 1).injective
  rw [← P.rep,one_mul]

theorem local_identity (P : LocalPlancherel) : P.f 1 = ∫ σ, P.A σ ∂P.pl := by
  rw [local_inversion,inv_one]
  simp [rep_one,inner_self_eq_norm_sq_to_K,P.unit]

theorem shell_meas : MeasurableSet (unitShell w) := by
  rw [shell_diff]
  exact Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet

variable {τ : fieldAt w → ℂ} {d : ℕ} (M : KirillovModel (F:=F) w τ d)

def torusMeasure : Measure K := ENNReal.ofReal (Real.sqrt (q^d)) • M.ν

theorem shell_mass :
    ∫ x, (unitShell w).indicator (fun _ => (1:ℂ)) x ∂torusMeasure w M = 1 := by
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hc := Real.sqrt_pos.mpr (pow_pos (zero_lt_one.trans hq) d)
  have hz := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
  rw [integral_indicator (shell_meas w),torusMeasure,kirillov_density hc _ M.ν μv _ M.density,
    integral_smul_measure,ENNReal.toReal_ofReal (inv_pos.mpr hz).le,Complex.real_smul,
    setIntegral_const,Complex.real_smul,shell_diff,
    measureReal_diff (Metric.closedBall_subset_closedBall (inv_lt_one_of_one_lt₀ hq).le)
      Metric.isClosed_closedBall.measurableSet (isCompact_closedBall _ _).measure_lt_top.ne,
    unit_radius,small_radius,mul_one,← Complex.ofReal_mul,inv_mul_cancel₀ hz.ne',Complex.ofReal_one]

variable {t : LocalTests F} (R : TestRealization w M t)

def torusAt (y : K) (hy : y ≠ 0) : M.P.G :=
  R.e (projAt w ⟨diagAt w y,by simp [diagAt,det_fin_two,hy]⟩)

def dilationLaw : Prop :=
  ∀ σ y hy z, M.W σ (M.P.ρ σ (torusAt w M R y hy)⁻¹ (M.P.h σ)) z =
    M.W σ (M.P.h σ) (z/y)

def torusValue (y : K) : ℂ :=
  if hy : y ≠ 0 then M.P.f (torusAt w M R y hy) else 0

def torusMass : ℂ := ∫ y, torusValue w M R y ∂torusMeasure w M

theorem torus_coefficient (hd : dilationLaw w M R) (σ : M.P.Ω) (y : K) (hy : y ≠ 0) :
    inner (𝕜:=ℂ) (M.P.h σ) (M.P.ρ σ (torusAt w M R y hy)⁻¹ (M.P.h σ)) =
      (unitShell w).indicator (fun _ => (1:ℂ)) y := by
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  let c := Real.sqrt (q^d)
  have hc : 0 < c := Real.sqrt_pos.mpr (pow_pos (zero_lt_one.trans hq) d)
  let U := M.W σ (M.P.h σ)
  let V := M.W σ (M.P.ρ σ (torusAt w M R y hy)⁻¹ (M.P.h σ))
  let I := (unitShell w).indicator (fun _ => (1:ℂ))
  have hu : normalizedKirillov c M.Δ U = I := M.vector σ
  have hv (z) : normalizedKirillov c M.Δ V z = I (z/y) := by
    rw [← hu,normalizedKirillov,normalizedKirillov,← mul_div_assoc]
    exact congrArg (_ * ·) (hd σ y hy (M.Δ*z))
  have he (z) : conj (normalizedKirillov c M.Δ U z) * normalizedKirillov c M.Δ V z =
      I z * I y := by
    rw [hu,hv]
    by_cases hz : z ∈ unitShell w
    · have e : z / y ∈ unitShell w ↔ y ∈ unitShell w := by
        change ‖z/y‖ = 1 ↔ ‖y‖ = 1
        rw [norm_div,div_eq_one_iff_eq (norm_ne_zero_iff.mpr hy),show ‖z‖ = 1 from hz,eq_comm]
      simp only [I,Set.indicator,hz,e,if_true,map_one]
    simp [I,hz]
  rw [M.isometry,← kirillov_transport hc (delta_ne w M) M.ν (M.inv M.Δ (delta_ne w M)) U V]
  simp_rw [he]
  rw [integral_mul_const,show (∫ z, I z ∂(ENNReal.ofReal c • M.ν)) = 1 from shell_mass w M,one_mul]

theorem torus_profile (hd : dilationLaw w M R) (y : K) :
    torusValue w M R y =
      (unitShell w).indicator (fun _ => (1:ℂ)) y * ∫ σ, M.P.A σ ∂M.P.pl := by
  by_cases hy : y ≠ 0
  · rw [torusValue,dif_pos hy,local_inversion]
    simp_rw [torus_coefficient w M R hd _ y hy,integral_mul_const,mul_comm]
  simp [torusValue,not_ne_iff.mp hy,unitShell]

theorem torus_scalar (hd : dilationLaw w M R) :
    torusMass w M R = M.P.f 1 ∧ M.P.f 1 = ∫ σ, M.P.A σ ∂M.P.pl := by
  refine ⟨?_,local_identity M.P⟩
  unfold torusMass
  simp_rw [torus_profile w M R hd]
  rw [integral_mul_const,shell_mass,one_mul,local_identity]

end QuadraticTwists.Hilbert.Hecke
