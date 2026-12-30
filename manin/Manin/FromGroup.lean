import Manin.FromAdelic
import Manin.GroupBoundary
import Manin.GroupFamily

/-! §4, case (G). The comparison is now an estimate for periodized
functions on the group. All smoothing measures and their bounds are
constructed from the same Haar and boundary data. -/

namespace Manin

open Set Filter MeasureTheory Topology

variable {A E K B Z : Type*} [MeasurableSpace A] [TopologicalSpace A]
    [CompactSpace A] [T2Space A] [OpensMeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace (E →L[ℝ] ℝ)]
    [BorelSpace (E →L[ℝ] ℝ)] [FiniteDimensional ℝ E]
    [Fintype B] [AddCommGroup B] [MeasurableSpace Z]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [BorelSpace Z] [FiniteDimensional ℝ Z] {r : ℕ}
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [LocallyCompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableMul K] {Γ : Subgroup K} [DiscreteTopology Γ]
    {dt : Measure (E →L[ℝ] ℝ)} [dt.IsAddHaarMeasure]
    {D D' : CountingData Γ A (E →L[ℝ] ℝ)} {a : E} {C : Set E}
    {ω : Measure A} {ev : B → A → ℂ} {m : A → (E →L[ℝ] ℝ)}
    (H : AdelicData D C dt ω ev K Z r)
    {u : K → (E →L[ℝ] ℝ)} (hu : ∀ g, (H.chart (u g)).1 = H.u g)
    (h : GroupHeight D (ContinuousLinearMap.apply ℝ ℝ a) u H.ξ)
    (dg : Measure K) [dg.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts dg] [dg.IsOpenPosMeasure]
    (hν : H.ν = dg.withDensity (fun g => ENNReal.ofReal (Real.exp (-(u g a)))))
    (hΓ : IsClosed (Γ : Set K))
    {act : K × A → A} (hact : Continuous act) (h1 : ∀ y, act (1,y) = y)
    (heq : ∀ k (x : Γ), H.ξ ((x : K) * k) = act (k,D.adelic x))
    {Level : Subgroup K → Prop}
    (hl : ∀ W ∈ 𝓝 (1 : K), ∃ J : Subgroup K, Level J ∧ IsCompact (J : Set K) ∧ (J : Set K) ⊆ W)
    {U₀ : Set K} (hU₀ : U₀ ∈ 𝓝 (1 : K))
    (hm : MetricShift D D' (ContinuousLinearMap.apply ℝ ℝ a) m)

include hu h hν hΓ hact h1 heq hl hU₀ hm in
theorem commonLimits_of_periodComparison [ω.IsOpenPosMeasure]
    {G : Finset E} {X : Set A}
    (e : (E →L[ℝ] ℝ) ≃L[ℝ] ((Fin (D'.b-1) → ℝ) × ℝ)) (he : ∀ t, (e t).2 = t a)
    (hσ : D'.sigma = quotientSlice dt e C) (ha : a ∈ interior C)
    (hgen : C ⊆ closure {y | ∃ c : E → ℝ, (∀ g ∈ G, 0 ≤ c g) ∧ y = ∑ g ∈ G, c g • g})
    (hp : ∃ p : E →L[ℝ] ℝ, p ≠ 0 ∧ ∀ g ∈ G, 0 < p g)
    (hlow : ∀ g ∈ G, ∃ L : ℝ, ∀ x, L ≤ D.multiheight x g)
    (hc : ∀ J : Set (E →L[ℝ] ℝ), IsCompact J → J ⊆ interior (dualRegion C) →
      PeriodComparison dg Level U₀ Γ H.ν u H.ξ (atTop ×ˢ (⊤ : Filter J))
        (fun p : ℝ × J => Real.log p.1 • (p.2 : E →L[ℝ] ℝ)) (comparisonMean H))
    (hU : range D.adelic ⊆ X) (hX : X ⊆ brauerSet ev) :
    CommonLimits D' dt C a X (brauerSet ev) (shiftedAmbient ω a m) := by
  have hb := volumeBoxBound_of_boundary H hu
  let F := groupFamily h dg hν hΓ hb hact h1 heq hl hU₀
  apply commonLimits_of_adelicComparison H F hm e he hσ ha hgen hp hlow _ hU hX
  intro J hJ hC
  exact bumpError_of_periodComparison h dg hν hΓ hb hact h1 heq hl hU₀ (hc J hJ hC)

end Manin
