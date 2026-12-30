import Manin.AdelicData
import Manin.GroupUpper

/-! §4, case (G) of Lemma 4.2. Project each full height ball to a
boundary ball and use Proposition 3.1 with the same measure ν. -/

namespace Manin

open Set MeasureTheory

variable {P A E B Y Z : Type*} [MeasurableSpace A] [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace (E →L[ℝ] ℝ)]
    [Fintype B] [AddCommGroup B] [MeasurableSpace Y] [MeasurableSpace Z]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {r : ℕ}
    {C : Set E} {dt : Measure (E →L[ℝ] ℝ)} {ω : Measure A} {ev : B → A → ℂ}

/-- The projection is Lipschitz. The volume bound therefore pulls back
even without using that the lifted character space is trivial in (G). -/
theorem volumeBoxBound_of_boundary {D : CountingData P A (E →L[ℝ] ℝ)}
    (H : AdelicData D C dt ω ev Y Z r) {u : Y → (E →L[ℝ] ℝ)}
    (hu : ∀ y, (H.chart (u y)).1 = H.u y) : VolumeBoxBound H.ν u := by
  intro R
  obtain ⟨M, hM, hb⟩ := H.bounded (‖H.chart.toContinuousLinearMap‖ * R)
  refine ⟨M, hM, fun t => (measure_mono ?_).trans (hb (H.chart t).1)⟩
  intro y hy
  rw [mem_preimage, Metric.mem_closedBall, dist_eq_norm] at hy ⊢
  rw [← hu]
  change ‖(H.chart (u y) - H.chart t).1‖ ≤ _
  rw [← map_sub]
  exact (norm_fst_le _).trans ((H.chart.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableMul K] [LocallyCompactSpace K]
    [FiniteDimensional ℝ E] [CompactSpace A] [BorelSpace (E →L[ℝ] ℝ)]
    {Γ : Subgroup K} [DiscreteTopology Γ] {D : CountingData Γ A (E →L[ℝ] ℝ)}
    {u : K → (E →L[ℝ] ℝ)} {a : E}

/-- Use the boundary height volume estimate of the same adelic data
for both the inverse-height sums and the counting bound in (G). -/
theorem upper_of_groupBoundary (H : AdelicData D C dt ω ev K Z r)
    (hu : ∀ g, (H.chart (u g)).1 = H.u g)
    (h : GroupHeight D (ContinuousLinearMap.apply ℝ ℝ a) u H.ξ)
    (dg : Measure K) [dg.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts dg] [dg.IsOpenPosMeasure]
    (hν : H.ν = dg.withDensity (fun g => ENNReal.ofReal (Real.exp (-(u g a)))))
    (hΓ : IsClosed (Γ : Set K)) (hdim : Module.finrank ℝ E = D.b) (ha : a ∈ interior C)
    (hne : a ≠ 0) (hs : TranslatedConeSupport D C) :
    (∀ R : ℝ, ∃ M : ℝ, ∀ t : E →L[ℝ] ℝ, ∃ m : ℝ, m ≤ M ∧
      HasSum (fun x => if ‖D.multiheight x - t‖ ≤ R then (D.height x)⁻¹ else 0) m) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T : ℝ, 2 ≤ T → ((D.window T).card : ℝ) ≤ M * scale D.b T :=
  upper_of_groupVolume h dg hν hΓ (volumeBoxBound_of_boundary H hu) hdim ha hne hs

end Manin
