import HilbertRealSeparated
import HilbertMixedRealDensity

/-! §25, v1 lines 5673–5766. Evaluate the real part of each projected
orbit integral on separate tuples. The density belongs to the measure
on both components of the real unit group. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
open scoped ENNReal

theorem mixed_real_specialization {ι : Type} [Fintype ι] (ρ : Measure ℝˣ) [ρ.IsHaarMeasure]
    (hρ : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (n : ι → ℕ) (hn : ∀ i, 3 ≤ n i) (he : ∀ i, Even (n i + 1)) (δ : ι → Option ℝ) :
    let μ := (Measure.pi fun _ : ι => ρ).prod (volume : Measure (ι → ℝ))
    let f := fun p : (ι → ℝˣ) × (ι → ℝ) =>
      ∏ i, mixedRealRaw (n i) (δ i) ((p.1 i).val, p.2 i)
    Integrable f μ ∧
    (∫ p, ‖f p‖ ∂μ) =
      ∏ i, ∫ p, ‖mixedRealRaw (n i) (δ i) p‖
        ∂(volume.withDensity (fun z : ℝ => ENNReal.ofReal (|z|⁻¹))).prod volume ∧
    (∫ p, f p ∂μ) = ∏ i, mixedArch (n i) (δ i) := by
  have h := fun i => mixed_real_density (n i) (hn i) (he i) (δ i)
  obtain ⟨hi,ha,hv⟩ := mixed_real_separated ρ hρ
    (fun i => mixedRealRaw (n i) (δ i)) (fun i => (h i).1)
  exact ⟨hi,ha,hv.trans (Finset.prod_congr rfl fun i _ => (h i).2)⟩

end QuadraticTwists.Hilbert.Hecke
