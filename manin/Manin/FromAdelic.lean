import Manin.AdelicData
import Manin.ShiftedLimits

/-! §4. Supply the mean from the boundary volume statement and the
unramified Brauer data. The comparison estimates now refer to the
integral in (4.4) explicitly. -/

namespace Manin

open Filter MeasureTheory Set

variable {P A E K B Y Z : Type*} [MeasurableSpace A] [TopologicalSpace A]
    [CompactSpace A] [T2Space A] [OpensMeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace (E →L[ℝ] ℝ)]
    [BorelSpace (E →L[ℝ] ℝ)] [FiniteDimensional ℝ E]
    [Fintype B] [AddCommGroup B] [MeasurableSpace Y] [MeasurableSpace Z]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [BorelSpace Z] [FiniteDimensional ℝ Z] {r : ℕ}
    [TopologicalSpace K] [Monoid K] [MeasurableSpace K]
    [LocallyCompactSpace K] [OpensMeasurableSpace K]
    {dt : Measure (E →L[ℝ] ℝ)} [dt.IsAddHaarMeasure]
    {D D' : CountingData P A (E →L[ℝ] ℝ)} {a : E} {C : Set E}
    {ω : Measure A} {ev : B → A → ℂ} {m : A → (E →L[ℝ] ℝ)}
    (H : AdelicData D C dt ω ev Y Z r)
    (F : SmoothingFamily D (ContinuousLinearMap.apply ℝ ℝ a) K)
    (h : MetricShift D D' (ContinuousLinearMap.apply ℝ ℝ a) m)

include h in
/-- The common estimate uses compact interior directions. The arithmetic
volume limit concerns the original metric. The target uses the shifted
ambient measure restricted to the rational closure. -/
theorem commonLimits_of_adelicComparison [Nonempty P] [ω.IsOpenPosMeasure]
    {G : Finset E} {X : Set A}
    (e : (E →L[ℝ] ℝ) ≃L[ℝ] ((Fin (D'.b-1) → ℝ) × ℝ)) (he : ∀ t, (e t).2 = t a)
    (hσ : D'.sigma = quotientSlice dt e C) (ha : a ∈ interior C)
    (hgen : C ⊆ closure {y | ∃ c : E → ℝ, (∀ g ∈ G, 0 ≤ c g) ∧ y = ∑ g ∈ G, c g • g})
    (hp : ∃ p : E →L[ℝ] ℝ, p ≠ 0 ∧ ∀ g ∈ G, 0 < p g)
    (hlow : ∀ g ∈ G, ∃ L : ℝ, ∀ x, L ≤ D.multiheight x g)
    (hc : CompactBumpError F C (comparisonMean H))
    (hU : range D.adelic ⊆ X) (hX : X ⊆ brauerSet ev) :
    CommonLimits D' dt C a X (brauerSet ev) (shiftedAmbient ω a m) := by
  have hs := clopen_of_adelicData H
  exact commonLimits_of_shiftedComparison h F e he hσ ha hgen hp hlow
    (meanLimit_of_adelicData H) hc H.restricted (beta_pos_of_adelicData H)
    hU hX hs.isClosed hs.isOpen

include h in
/-- Additional conclusion in (H), with the stronger comparison range. -/
theorem movingFormula4_of_adelicComparison
    (hc : BumpError F (deepFilter C) id (comparisonMean H)) : MovingFormula4 D' dt C a :=
  movingFormula4_of_shiftedComparison h F (meanLimit_of_adelicData H) hc

end Manin
