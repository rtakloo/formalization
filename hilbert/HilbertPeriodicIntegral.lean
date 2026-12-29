import HilbertPeriodicCover
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.Complex.Basic

/-! §24. Integrability on the original additive fundamental domain
follows from continuity and periodicity alone. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Set
variable {Γ G : Type} [AddGroup Γ] [Countable Γ] [MeasurableSpace Γ]
    [AddCommGroup G] [MeasurableSpace G] [AddAction Γ G] [MeasurableVAdd Γ G]
    [TopologicalSpace G] [T2Space G] [IsTopologicalAddGroup G]
    [BorelSpace G] [MeasurableAdd G]
    {μ : Measure G} [VAddInvariantMeasure Γ G μ] [μ.IsAddLeftInvariant] [μ.Regular]
    {s : Set G} (hs : IsAddFundamentalDomain Γ s μ)
    (vol : (μ.restrict s).real univ = 1)
    (shift : ∀ (γ : Γ) (x y : G), γ +ᵥ (x+y) = (γ +ᵥ x)+y)
    {f : G → ℂ} (hc : Continuous f) (hp : ∀ (γ : Γ) x, f (γ +ᵥ x) = f x)

include hs vol shift hc hp

theorem periodic_bound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨J,hJ,he⟩ := periodic_cover hs vol shift
  obtain ⟨C,hC⟩ := hJ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C,fun x => ?_⟩
  obtain ⟨γ,hγ⟩ := he x
  rw [← hp γ x]
  exact hC _ hγ

theorem periodic_integrable : Integrable f (μ.restrict s) := by
  letI : IsFiniteMeasure (μ.restrict s) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,volume_one_iff.mp vol]
    exact ENNReal.one_lt_top⟩
  obtain ⟨C,hC⟩ := periodic_bound hs vol shift hc hp
  exact (integrable_const C).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall hC)

end QuadraticTwists.Hilbert.Hecke
