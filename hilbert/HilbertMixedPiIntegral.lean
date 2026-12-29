import HilbertMixedGeometricEstimate
import Mathlib.MeasureTheory.Integral.Pi

/-! §25. Finite products of integrable functions on the specified local measures. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory

theorem mixed_pi_integral {ι : Type} [Fintype ι] {X : ι → Type}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [hμ : ∀ i, SigmaFinite (μ i)]
    (f : ∀ i, X i → ℂ) (hf : ∀ i, Integrable (f i) (μ i)) :
    Integrable (fun x : ∀ i, X i => ∏ i, f i (x i)) (Measure.pi μ) ∧
      (∫ x : ∀ i, X i, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫ x, f i x ∂μ i := by
  letI : ∀ i, MeasureSpace (X i) := fun i => { volume := μ i }
  letI : ∀ i, SigmaFinite (volume : Measure (X i)) := hμ
  exact ⟨Integrable.fintype_prod_dep (f := f) hf, integral_fintype_prod_eq_prod ι f⟩

end QuadraticTwists.Hilbert.Hecke
