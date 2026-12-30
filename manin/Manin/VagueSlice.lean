import Manin.FullSlice
import Manin.PushSlice
import Manin.FromGenerators

/-! §4. Equation (4.8) for the actual normalized pushforward and
all compactly supported continuous complex test functions. -/

namespace Manin

open MeasureTheory Filter Set Topology

variable {P A : Type*} [MeasurableSpace A] [TopologicalSpace A] [CompactSpace A]
    [T2Space A] [OpensMeasurableSpace A]

/-- Recover the formula with π and the inverse-height point measure. -/
theorem vagueSlice_of_products {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {D : CountingData P A V}
    (κ : V →L[ℝ] ℝ) (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    (hβ : 0 ≤ D.beta) (hp : VagueProducts D) :
    SliceConvergence (fun B : ℝ => ENNReal.ofReal ((Real.log B ^ (D.b - 1))⁻¹) •
      (inverseHeightMeasure D).map (sliceMap κ B)) (limitSlice D) atTop := by
  obtain ⟨hν,hμ,h⟩ := sliceConvergence_of_vagueProducts hβ hp
  refine ⟨hν, ?_, fun F hF hk => (h F hF hk).congr' ?_⟩
  · filter_upwards [hμ, eventually_gt_atTop (1 : ℝ)] with B hB hB'
    rwa [map_inverseHeightMeasure D κ hh hB']
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB
    rw [map_inverseHeightMeasure D κ hh hB]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)]
    {D : CountingData P A (E →L[ℝ] ℝ)} {a : E} {C : Set E}
    {dt : Measure (E →L[ℝ] ℝ)} [dt.IsAddHaarMeasure]

theorem vagueSlice_of_translated
    (e : (E →L[ℝ] ℝ) ≃L[ℝ] ((Fin (D.b-1) → ℝ) × ℝ)) (he : ∀ t, (e t).2 = t a)
    (hσ : D.sigma = quotientSlice dt e C) (hβ : 0 ≤ D.beta)
    (hs : TranslatedConeSupport D C) (hh : LogHeightPairing D a)
    (hb : ∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r))
    (ht : ∀ u ∈ interior (dualRegion C), TranslatedAt D dt u) :
    SliceConvergence (fun B : ℝ => ENNReal.ofReal ((Real.log B ^ (D.b - 1))⁻¹) •
      (inverseHeightMeasure D).map (sliceMap (ContinuousLinearMap.apply ℝ ℝ a) B))
      (limitSlice D) atTop := by
  apply vagueSlice_of_products (D := D) (ContinuousLinearMap.apply ℝ ℝ a) hh hβ
  have hx : ∀ x, (e (D.multiheight x)).2 = Real.log (D.height x) :=
    fun x => (he _).trans (hh x)
  have hd : Module.finrank ℝ (Fin (D.b-1) → ℝ) = D.b - 1 := by
    rw [Module.finrank_pi, Fintype.card_fin]
  obtain ⟨ν,hν,hdt⟩ := exists_transverse_haar dt e
  rw [quotientSlice_eq dt e C hdt] at hσ
  exact vagueProducts_of_translated e hd hx hdt hσ hs hb ht

end Manin
