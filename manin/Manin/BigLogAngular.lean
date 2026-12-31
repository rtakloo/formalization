import Manin.BigTransverse
import Manin.BigSlabGrid
import Manin.BigTestSlab

/-! Proposition 11.1. Apply the transverse integral to the log-height
coordinates for the exponentially tilted measure. The angle has the
simplex mass, before the radial integral introduces the factor 1/a. -/
namespace Manin
open MeasureTheory Set Filter Topology Asymptotics

variable {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (ℓ : Fin (n+1) → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    {μ : Measure Y} {u : Y → Fin (n+1) → ℝ} {r : Fin (n+1) → ℝ}
    {H φ : Y → ℝ} {a A : ℝ}

/-- The tilted measure is independent of the bounded test. -/
noncomputable def bigTilt (μ : Measure Y) (H : Y → ℝ) (a : ℝ) : Measure Y :=
  bumpMeasure μ (fun y => Real.exp (-a * Real.log (H y)))

include hℓ in
theorem big_log_angular (hH : ∀ y, 0 < H y) (hm : Measurable H)
    (hu : Measurable u) (hr : ∀ y, r ≤ u y)
    (hh : ∀ y, Real.log (H y) = ∑ j, ℓ j * u y j)
    (hb : VolumeBoxBound (bigTilt μ H a) u)
    (hf : Measurable φ) (hc : ∃ C : ℝ, ∀ y, ‖φ y‖ ≤ C)
    (ht : ∀ ψ : (Fin (n+1) → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun z => ∫ y, (φ y : ℂ) * ψ (u y - z) ∂bigTilt μ H a) atTop
        (𝓝 ((A : ℂ) * ∫ x, ψ x))) :
    BigTestAngular μ H φ a (n+1) (A * (1 / ((n.factorial : ℝ) * ∏ j, ℓ j))) := by
  intro q hq hk
  have hp : Measurable (fun y => (φ y : ℂ)) := Complex.continuous_ofReal.measurable.comp hf
  obtain ⟨C,hC⟩ := hc
  have hlim := big_transverse ℓ hℓ hu hr hh hb hp
    ⟨C,fun y => by simpa only [Complex.norm_real] using hC y⟩ ht hq hk
  have hw : Measurable (fun y => Real.exp (-a * Real.log (H y))) :=
    (measurable_const.mul hm.log).exp
  rw [integral_complex_ofReal] at hlim
  apply Filter.tendsto_ofReal_iff.mp
  simp only [Complex.ofReal_mul]
  apply (hlim.comp Real.tendsto_log_atTop).congr'
  refine Eventually.of_forall fun B => ?_
  dsimp only [Function.comp_apply]
  rw [bigTilt,bumpMeasure,integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), Nat.add_sub_cancel,
    Complex.ofReal_div,← integral_complex_ofReal]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,Complex.real_smul,
    Real.rpow_def_of_pos (hH y),mul_comm (Real.log (H y)) (-a),
    Complex.ofReal_mul,Complex.ofReal_mul]
  ring

include hℓ in
theorem big_log_plain (hH : ∀ y, 0 < H y) (hm : Measurable H)
    (hu : Measurable u) (hr : ∀ y, r ≤ u y)
    (hh : ∀ y, Real.log (H y) = ∑ j, ℓ j * u y j)
    (hb : VolumeBoxBound (bigTilt μ H a) u)
    (ht : ∀ ψ : (Fin (n+1) → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun z => ∫ y, ψ (u y - z) ∂bigTilt μ H a) atTop
        (𝓝 ((A : ℂ) * ∫ x, ψ x))) :
    BigAngularTests μ (fun y => Real.log (H y)) a (n+1)
      (A * (1 / ((n.factorial : ℝ) * ∏ j, ℓ j))) := by
  have h := big_log_angular ℓ hℓ hH hm hu hr hh hb (φ := fun _ => 1) measurable_const
    ⟨1,fun _ => le_of_eq norm_one⟩ (A := A) (by simpa only [Complex.ofReal_one,one_mul] using ht)
  intro q hq hk
  simpa only [one_mul,Real.rpow_def_of_pos (hH _),mul_comm _ (-a)] using h q hq hk

end Manin
