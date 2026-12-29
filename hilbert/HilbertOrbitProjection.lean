import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Complex.Basic

/-! §25. A finite-coordinate description on a cylinder, including
the support restriction in the pushforward of Haar measure. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Finset

def massIntegral {U : Type} [MeasurableSpace U] (μ : Measure U) (f : U → ℂ) :=
  ∫ x, ‖f x‖ ∂μ

theorem cylinder_integral {U Y : Type} [MeasurableSpace U] [MeasurableSpace Y]
    {μ : Measure U} {ν : Measure Y} {s : Set U} (hs : MeasurableSet s)
    (p : U → Y) (hp : MeasurePreserving p (μ.restrict s) ν)
    (f : Y → ℂ) (hi : Integrable f ν) (u : U → ℂ)
    (hu : u =ᵐ[μ] s.indicator (f ∘ p)) :
    Integrable u μ ∧ (∫ x, u x ∂μ) = ∫ y, f y ∂ν ∧
      massIntegral μ u = massIntegral ν f := by
  have hc : IntegrableOn (f ∘ p) s μ :=
    (hp.integrable_comp hi.aestronglyMeasurable).mpr hi
  have hmap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Y → E}
      (hg : Integrable g ν) : (∫ x in s, g (p x) ∂μ) = ∫ y, g y ∂ν := by
    have ht := hg.aestronglyMeasurable
    rw [← hp.map_eq] at ht
    exact (integral_map hp.measurable.aemeasurable ht).symm.trans (by rw [hp.map_eq])
  refine ⟨(hc.integrable_indicator hs).congr hu.symm,?_,?_⟩
  · rw [integral_congr_ae hu,integral_indicator hs]
    exact hmap hi
  · unfold massIntegral
    have e : (fun x => ‖u x‖) =ᵐ[μ] s.indicator (fun x => ‖f (p x)‖) := by
      filter_upwards [hu] with x hx
      by_cases h : x ∈ s <;> simp [hx,h]
    rw [integral_congr_ae e,integral_indicator hs]
    exact hmap hi.norm

theorem tensor_integral {V : Type} [Fintype V] {Y : V → Type}
    [∀ j, MeasureSpace (Y j)] [∀ j, SigmaFinite (volume : Measure (Y j))]
    (f : ∀ j, Y j → ℂ) (hi : ∀ j, Integrable (f j)) :
    let u := fun z : (∀ j, Y j) => ∏ j, f j (z j)
    Integrable u ∧ (∫ z, u z) = ∏ j, ∫ y, f j y ∧
      massIntegral volume u = ∏ j, massIntegral volume (f j) := by
  intro u
  refine ⟨Integrable.fintype_prod_dep hi,integral_fintype_prod_eq_prod V f,?_⟩
  simp only [massIntegral,u,norm_prod]
  exact integral_fintype_prod_eq_prod V (E := Y) (fun j y => ‖f j y‖)

end QuadraticTwists.Hilbert.Hecke
