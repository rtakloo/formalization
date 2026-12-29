import HilbertMixedMeasurable
import HilbertMixedMajorIntegral

/-! §25. The finite spherical cover controls the absolute regular
integral and its support uniformly in the orbit parameter. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

def mixedExcludedAbs (t : K) : ℝ :=
  ∫ p, ‖mixedExcluded w L t p‖ ∂mixedMeasure w L

theorem mixed_local_bound (hc : BallConductor (F:=F) w τ d) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ t : K,
      Integrable (mixedExcluded w L t) (mixedMeasure w L) ∧ mixedExcludedAbs w L t ≤ C ∧
        (mixedExcludedAbs w L t ≠ 0 → ‖t‖ ≤ q^n) := by
  obtain ⟨B,l,hB,h⟩ := mixed_excluded_cover w L hc
  refine ⟨∑ i ∈ l, ((2*(i+1) : ℕ) : ℝ) * q^i * B,l.sup id,
    sum_nonneg (fun _ _ => by positivity),?_⟩
  intro t
  have hi (i : ℕ) (_ : i ∈ l) := (mixed_major_integral w L B hB t i).1
  have hs : Integrable (fun p => ∑ i ∈ l, mixedMajor w B t i p) (mixedMeasure w L) :=
    integrable_finset_sum l hi
  have hf : Integrable (mixedExcluded w L t) (mixedMeasure w L) :=
    hs.mono' (mixed_excluded_measurable w L hc t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => (h t p).1)
  refine ⟨hf,?_,?_⟩
  · refine (integral_mono hf.norm hs (fun p => (h t p).1)).trans ?_
    rw [integral_finset_sum l hi]
    exact sum_le_sum fun i _ => (mixed_major_integral w L B hB t i).2
  intro hn
  by_contra hbad
  have he (p : K × K) : mixedExcluded w L t p = 0 := by
    by_contra hp
    exact hbad ((h t p).2 hp)
  exact hn (by simp [mixedExcludedAbs,he])

end QuadraticTwists.Hilbert.Hecke
