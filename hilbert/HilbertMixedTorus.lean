import HilbertMixedFiber

/-! §25. Each integral valuation shell has multiplicative volume one.
The signed and absolute iterated integrals are evaluated separately. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "μ" => localHaar w.maximalIdeal
variable (ν : Measure (fieldAt w))
  (inv : ∀ a : fieldAt w, a ≠ 0 → MeasurePreserving (fun z => a*z) ν ν)
  (mass : ν (unitShell w) = 1)
include inv mass

theorem mixed_torus_mass (k : ℤ) : ν {z : K | ‖z‖ = q^(k:ℝ)} = 1 := by
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans
      (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  obtain ⟨p,hp⟩ := completion_generator w.maximalIdeal
  let a := (p:K)^k
  have ha : ‖a‖ = (q^(k:ℝ))⁻¹ := by
    rw [Real.rpow_intCast,← inv_zpow,← prime_norm _ _ hp,← norm_zpow]
  have hn : a ≠ 0 := norm_ne_zero_iff.mp (ha.symm ▸ (inv_pos.mpr (Real.rpow_pos_of_pos hq _)).ne')
  have hs : MeasurableSet (unitShell w) := (isClosed_eq continuous_norm continuous_const).measurableSet
  have he : {z : K | ‖z‖ = q^(k:ℝ)} = (fun z => a*z) ⁻¹' unitShell w := by
    ext z
    change ‖z‖ = q^(k:ℝ) ↔ ‖a*z‖ = 1
    rw [norm_mul,ha]
    have h := (Real.rpow_pos_of_pos hq (k:ℝ)).ne'
    constructor
    · intro e; rw [e,inv_mul_cancel₀ h]
    intro e
    exact mul_left_cancel₀ (inv_ne_zero h) (e.trans (inv_mul_cancel₀ h).symm)
  rw [he,(inv a hn).measure_preimage hs.nullMeasurableSet,mass]

variable {τ : fieldAt w → ℂ} (hc : BallConductor (F:=F) w τ 0)
include hc

theorem mixed_torus (r : ℕ) :
    (∫ z, (∫ b, τ b * sphericalMatrix w r (mixedMatrix z none b) ∂μ) ∂ν) =
      (shellWeight w r:ℂ) := by
  let S := {z : K | ‖z‖ = q^(-(r:ℝ))}
  have hs : MeasurableSet S := (isClosed_eq continuous_norm continuous_const).measurableSet
  have hm : ν S = 1 := by simpa [S] using mixed_torus_mass w ν inv mass (-(r:ℤ))
  simp_rw [mixed_additive w τ hc]
  have he (z : K) : (if ‖z‖ = q^(-(r:ℝ)) then (shellWeight w r:ℂ) else 0) = S.indicator (fun _ => (shellWeight w r:ℂ)) z := by simp [S,Set.indicator]
  simp_rw [he]
  rw [integral_indicator hs,setIntegral_const,measureReal_def,hm,ENNReal.toReal_one,one_smul]

theorem mixed_torus_absolute (r : ℕ) :
    Integrable (fun z => ∫ b, ‖τ b * sphericalMatrix w r (mixedMatrix z none b)‖ ∂μ) ν ∧
    (∫ z, (∫ b, ‖τ b * sphericalMatrix w r (mixedMatrix z none b)‖ ∂μ) ∂ν) =
      ∑ j ∈ range (r+1), q^(r-j) * shellWeight w r := by
  let S := fun j : ℕ => {z : K | ‖z‖ = q^((r:ℝ)-2*j)}
  have hs (j) : MeasurableSet (S j) := (isClosed_eq continuous_norm continuous_const).measurableSet
  have hm (j : ℕ) : ν (S j) = 1 := by
    simpa [S] using mixed_torus_mass w ν inv mass ((r:ℤ)-2*j)
  let f := fun j : ℕ => (S j).indicator (fun _ => q^(r-j) * shellWeight w r)
  have hi (j) : Integrable (f j) ν := by
    apply IntegrableOn.integrable_indicator _ (hs j)
    exact integrableOn_const.mpr (Or.inr (by rw [hm]; exact ENNReal.one_lt_top))
  have he (z : K) : (∫ b, ‖τ b * sphericalMatrix w r (mixedMatrix z none b)‖ ∂μ) =
      ∑ j ∈ range (r+1), f j z := by
    rw [(mixed_fiber_absolute w hc z r).2]
    apply sum_congr rfl
    intro j _
    simp [f,S,Set.indicator,ite_mul]
  simp_rw [he]
  refine ⟨integrable_finset_sum _ (fun j _ => hi j),?_⟩
  rw [integral_finset_sum _ (fun j _ => hi j)]
  apply sum_congr rfl
  intro j _
  unfold f
  rw [integral_indicator (hs j),setIntegral_const,measureReal_def,hm,ENNReal.toReal_one,one_smul]

end QuadraticTwists.Hilbert.Hecke
