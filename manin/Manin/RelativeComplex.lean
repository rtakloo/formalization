import Manin.NilRecovery
import Manin.NilScalar

/-! Conclusion of (S). Recover the complex test along the chosen
direction filter from three nonnegative windows. The inverse-height
measure need only be finite after inserting each window. -/

namespace Manin
open MeasureTheory Filter Topology

variable {D W : Type*} [MeasurableSpace D] {ν : Measure D} {F : D → ℂ}

/-- The same decomposition as in nil_integral_recovery gives absolute
integrability of the product before taking a limit. -/
theorem relative_integrable_recovery {z : D → ℂ}
    (hi : ∀ j, Integrable (fun x => F x * (nilPart j (z x) : ℂ)) ν) :
    Integrable (fun x => F x * z x) ν := by
  have hs : Integrable (fun x => ∑ j, recovery j * (F x * (nilPart j (z x) : ℂ))) ν :=
    integrable_finset_sum _ fun j _ => (hi j).const_mul (recovery j)
  refine hs.congr (Eventually.of_forall fun x => ?_)
  symm
  calc
    _ = F x * ∑ j : Fin 3, recovery j * (nilPart j (z x) : ℂ) :=
      congrArg (F x * ·) (recover_components ‖z x‖ (z x))
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    {u : D → W} {B : ℝ}

theorem relative_window_integrable (hu : Measurable u) (hF : Measurable F)
    (hB : ∀ x, ‖F x‖ ≤ B) {f : W → ℝ} (hc : Continuous f) (hn : ∀ w, 0 ≤ f w)
    (t : W) (hfin : IsFiniteMeasure (nilWindow ν u f t)) :
    Integrable (fun x => F x * (f (u x - t) : ℂ)) ν := by
  letI := hfin
  have hi : Integrable F (nilWindow ν u f t) :=
    (integrable_const B).mono' hF.aestronglyMeasurable (Eventually.of_forall hB)
  have hm : Measurable (fun x => f (u x - t)) :=
    hc.measurable.comp ((continuous_id.sub continuous_const).measurable.comp hu)
  rw [nilWindow, integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  simp_rw [ENNReal.toReal_ofReal (hn _), Complex.real_smul, mul_comm (↑(f _) : ℂ)] at hi
  exact hi

theorem relative_complex {dw : Measure W} [IsFiniteMeasureOnCompacts dw]
    {l : Filter W} {ψ : W → ℂ} {a b : ℂ}
    (hu : Measurable u) (hF : Measurable F) (hB : ∀ x, ‖F x‖ ≤ B)
    (hc : Continuous ψ) (hs : HasCompactSupport ψ)
    (hl : ∀ f : W → ℝ, Continuous f → HasCompactSupport f → (∀ w, 0 ≤ f w) →
      (∀ t, IsFiniteMeasure (nilWindow ν u f t)) ∧
      Tendsto (fun t => ∫ x, F x ∂nilWindow ν u f t) l
        (𝓝 (a * ((∫ w, f w ∂dw : ℝ) : ℂ) * b))) :
    (∀ t, Integrable (fun x => F x * ψ (u x - t)) ν) ∧
    Tendsto (fun t => ∫ x, F x * ψ (u x - t) ∂ν) l
      (𝓝 (a * (∫ w, ψ w ∂dw) * b)) := by
  let f := fun j w => nilPart j (ψ w)
  have hfc (j) : Continuous (f j) := hc.norm.add ((component j).continuous.comp hc)
  have hfs (j) : HasCompactSupport (f j) := hs.comp_left (g := nilPart j) (by simp [nilPart])
  have hfn (j w) : 0 ≤ f j w := nil_part_nonneg j _
  have h (j) := hl (f j) (hfc j) (hfs j) (hfn j)
  have hi (j : Fin 3) (t : W) :=
    relative_window_integrable hu hF hB (hfc j) (hfn j) t ((h j).1 t)
  refine ⟨fun t => relative_integrable_recovery (z := fun x => ψ (u x - t))
    (fun j => hi j t), ?_⟩
  have hlim (j : Fin 3) : Tendsto (fun t => ∫ x, F x * (f j (u x - t) : ℂ) ∂ν) l
      (𝓝 (a * ((∫ w, f j w ∂dw : ℝ) : ℂ) * b)) :=
    (h j).2.congr' (Eventually.of_forall fun t => nil_window_integral hu (hfc j) (hfn j) t F)
  have he : (∫ w, ψ w ∂dw) = ∑ j, recovery j * ((∫ w, f j w ∂dw : ℝ) : ℂ) := by
    have hw (j) : Integrable (fun w => (1 : ℂ) * (nilPart j (ψ w) : ℂ)) dw := by
      simpa only [one_mul] using ((hfc j).integrable_of_hasCompactSupport (μ := dw) (hfs j)).ofReal
    simpa only [one_mul, integral_complex_ofReal] using
      (nil_integral_recovery (F := fun _ => 1) (z := ψ) hw)
  rw [he, Finset.mul_sum, Finset.sum_mul]
  have ht : (∑ j, a * (recovery j * ((∫ w, f j w ∂dw : ℝ) : ℂ)) * b) =
      ∑ j, recovery j * (a * ((∫ w, f j w ∂dw : ℝ) : ℂ) * b) := by
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [ht]
  exact (tendsto_finset_sum Finset.univ (fun j _ => (hlim j).const_mul (recovery j))).congr'
    (Eventually.of_forall fun t =>
      (nil_integral_recovery (z := fun x => ψ (u x - t)) (fun j => hi j t)).symm)

end Manin
