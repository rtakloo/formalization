import HilbertIndicatorIntegral
import HilbertRightRegular

/-! §24. Pull the integrated indicator identity back along the
fundamental domain of the left action. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
open scoped ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [LocallyCompactSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] [Countable Γ]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

local notation "Ω" => leftVolume Γ μ
local notation "H" => Lp ℂ 2 Ω

theorem rightRegular_integral {f : G → ℂ} (hc : Continuous f) (hi : Integrable f μ)
    (ρ : G → H ≃ₗᵢ[ℂ] H) (hr : ∀ v, Continuous (fun g => ρ g v))
    (he : ρ = rightRegular Γ μ)
    {s : Set (G ⧸ Γ)} (hs : MeasurableSet s) (hν : Ω s ≠ ∞) :
    ∀ᵐ x ∂μ.restrict (leftDomain Γ),
      isometricIntegral ρ hr hc hi (indicatorConstLp 2 hs hν (1 : ℂ)) (leftProjection Γ x) =
      ∫ g, f g * s.indicator (fun _ => (1 : ℂ)) (leftProjection Γ (x*g)) ∂μ := by
  letI := leftProjection_borel Γ
  letI := leftVolume_finite Γ μ
  subst ρ
  have h := indicator_integral_ae (quotientRight Γ) (quotientRight_joint_measurable Γ)
    hc hi hs (quotientRight_preserving Γ μ) _ hr (rightRegular_ae Γ μ) hν
  filter_upwards [(leftVolume_preserving Γ μ).quasiMeasurePreserving.ae h] with x hx
  simpa only [quotientRight_project] using hx

end QuadraticTwists.Hilbert.Hecke
