import Manin.LocalDiskTransport

/-! A change of center has no effect on the metric comparison.
Both parametrizations read the same affine coordinates. -/
namespace Manin
open MeasureTheory Set
open scoped ENNReal

variable {D Y X : Type*} [AddCommGroup D] [TopologicalSpace D] [TopologicalSpace Y] {U : Set D}

theorem chart_center_shift (c : Y → D) (E L : U ≃ₜ Y) {a b : D}
    (he : ∀ q, c (E q) = a + q.val) (hl : ∀ q, c (L q) = b + q.val) (q : U) :
    (L.symm (E q)).val = (a - b) + q.val := by
  have h := hl (L.symm (E q))
  rw [L.apply_symm_apply,he] at h
  calc
    _ = (b + (L.symm (E q)).val) - b := by rw [add_comm b,add_sub_cancel_right]
    _ = _ := by rw [← h,sub_eq_add_neg,sub_eq_add_neg,add_right_comm]

variable [MeasurableSpace D] [BorelSpace D] [MeasurableSpace X]

theorem chart_center_transport {σ : Measure U} (c : Y → D) (E L : U ≃ₜ Y) {a b : D}
    (he : ∀ q, c (E q) = a + q.val) (hl : ∀ q, c (L q) = b + q.val)
    (hs : ∀ (T : U ≃ₜ U), (∀ q, (T q).val = (a - b) + q.val) → σ.map T = σ)
    (f : Y → X) (hf : Measurable (fun q => f (L q)))
    {ρ τ : U → ℝ≥0∞} (hρ : ∀ q, ρ q = 1) (hτ : ∀ q, τ q = 1) :
    (σ.withDensity ρ).map (fun q => f (E q)) = (σ.withDensity τ).map (fun q => f (L q)) := by
  have h₁ : ρ = 1 := funext hρ
  have h₂ : τ = 1 := funext hτ
  rw [h₁,h₂,withDensity_one]
  let T := E.trans L.symm
  have ht := hs T (chart_center_shift c E L he hl)
  calc
    _ = (σ.map T).map (fun q => f (L q)) := by
      rw [Measure.map_map hf T.measurable]
      exact congrArg (fun g : U → X => σ.map g) (funext fun q => by simp [T])
    _ = _ := by rw [ht]

end Manin
