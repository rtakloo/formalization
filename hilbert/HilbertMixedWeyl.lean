import HilbertMixedInversion
import HilbertMixedCompact

/-! §25. Change the torus variable on the good Weyl cell. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "μ" => localHaar w.maximalIdeal
attribute [local instance] localMeas localBorel localProper hHaar
variable (ν : Measure (fieldAt w)) [SFinite ν]
    (inv : ∀ a : (fieldAt w), a ≠ 0 → MeasurePreserving (fun z => a*z) ν ν)
    (mass : ν (unitShell w) = 1) (τ : (fieldAt w) → ℂ) (hc : BallConductor (F:=F) w τ 0)

def mixedWeyl (r : ℕ) (p : K × K) : ℂ :=
  τ p.2 * sphericalMatrix w r (mixedMatrix p.1 (some 0) p.2)

theorem mixed_weyl_invert (r : ℕ) :
    mixedWeyl w τ r = mixedGood w τ r ∘ Prod.map (fun z => z⁻¹) id := by
  funext p
  rcases p with ⟨z,b⟩
  change τ b * sphericalMatrix w r (mixedMatrix z (some 0) b) =
    τ b * sphericalMatrix w r (mixedMatrix z⁻¹ none b)
  by_cases hz : z ≠ 0
  · rw [mixed_weyl_good w z b hz]
  have h (δ : Option K) : ¬ integralMatrix w (mixedMatrix 0 δ b) r := by
    rintro ⟨s,hs,_⟩
    rw [mixedMatrix_det,inv_zero,norm_zero,mul_zero] at hs
    have hp : 0 < q := by
      exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
    exact (Real.rpow_pos_of_pos hp _).ne hs
  simp [not_ne_iff.mp hz,sphericalMatrix,h]

include inv mass hc in
theorem mixed_weyl_integral (r : ℕ) :
    Integrable (mixedWeyl w τ r) (ν.prod μ) ∧
    (∫ p, mixedWeyl w τ r p ∂ν.prod μ) = (shellWeight w r : ℂ) ∧
    (∫ p, ‖mixedWeyl w τ r p‖ ∂ν.prod μ) =
      ∑ j ∈ range (r+1), q^(r-j) * shellWeight w r := by
  let ι := fun z : K => z⁻¹
  have hi : MeasurePreserving ι ν (ν.map ι) := ⟨measurable_inv,rfl⟩
  have hp := hi.prod (MeasurePreserving.id μ)
  obtain ⟨h,hs,ha⟩ := mixed_good_integral w (ν.map ι) (mixed_inv_dilation w ν inv)
    (mixed_inv_units w ν mass) τ hc r
  rw [mixed_weyl_invert]
  refine ⟨(hp.integrable_comp h.aestronglyMeasurable).mpr h,?_,?_⟩
  · rw [← hs,← hp.map_eq]
    exact (integral_map hp.measurable.aemeasurable
      (hp.map_eq.symm ▸ h.aestronglyMeasurable)).symm
  · rw [← ha,← hp.map_eq]
    exact (integral_map hp.measurable.aemeasurable
      (hp.map_eq.symm ▸ h.norm.aestronglyMeasurable)).symm

end QuadraticTwists.Hilbert.Hecke
