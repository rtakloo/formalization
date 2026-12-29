import HilbertMixedRealWindow
import HilbertMixedIdeleWindow
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "A" => AdeleRing (𝓞 F) F
variable (T : Finset (FinitePlace F))
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] localMeas localBorel localProper mixedUnitBorel mixedUnitCountable
  mixedIdeleMeas mixedIdeleBorel
variable (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) (ρ : Measure ℝˣ)

theorem mixed_window_mass [∀ w, SigmaFinite (ν w)] [SigmaFinite ρ]
    (h : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1) :
    ((Measure.pi (fun w : T => ν w.val)).prod (Measure.pi (fun _ : V => ρ))) (mixedIdeleWindow T) =
      (∏ _v : V, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)) := by
  letI : ∀ w : T, SigmaFinite (ν w.val) := fun w => inferInstance
  unfold mixedIdeleWindow
  rw [Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  simp only [h,prod_const_one,one_mul]

theorem mixed_window_bounds [ρ.IsHaarMeasure] :
    (∏ _v : V, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)) ≠ 0 ∧
      (∏ _v : V, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)) ≠ ∞ := by
  exact ⟨prod_ne_zero_iff.mpr (fun _ _ => (mixed_real_window ρ).1),
    ENNReal.prod_ne_top (fun _ _ => (mixed_real_window ρ).2)⟩

end QuadraticTwists.Hilbert.Hecke
