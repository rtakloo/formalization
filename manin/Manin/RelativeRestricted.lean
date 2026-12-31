import Manin.RelativeData
import Manin.RelativeChart
import Manin.RelativeIndicator

/-! Conclusion in (S). Outside the support of a fixed rectangle, the
same slice charts prove contraction for its restricted weight. -/

namespace Manin
open MeasureTheory ProbabilityTheory Set
open scoped Classical

variable {D W ι X C : Type*} {Y : ι → Type*} {Z G A₀ : Type} [Group A₀] [TopologicalSpace A₀]
    [IsTopologicalGroup A₀] [T1Space A₀]
    [MeasurableSpace D] [MeasurableSpace Z] [MeasurableSpace G]
    [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [BorelSpace G] [MeasurableMul G] {dg : Measure D} {m : Measure Z} {μ : Measure G}
    [SFinite m] [SFinite μ] [μ.IsHaarMeasure]
    {π : Measure X} [IsProbabilityMeasure π] [π.IsOpenPosMeasure]
    [∀ v, TopologicalSpace (Y v)] [∀ v, CompactSpace (Y v)] [∀ v, T2Space (Y v)]
    {T : G → C(X,X)} {d : Z × G → D} {u : D → W} {ψ : W → ℝ} {U : Set (A₀ × G)}
    {x : D → X} {y : D → (∀ v, Y v)} {v : ι} {η : A₀ × G → Y v}
    {R : C → X → X} {χ : C → ℂ} {L : ι → Set (X → X)}
    {bad : Finset ι} {ν : Measure D}

variable [∀ v, MeasurableSpace (Y v)] {F : ∀ v, Set (Y v)} {S : Finset ι}
    {p : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] [MeasurableAdd ℤ_[p]]
    {θ : AddChar ℚ_[p] ℂ} {f : G → ℚ_[p]} {N r : ℕ}

theorem relative_restricted_slice (B : G →* (Lp ℂ 2 π ≃ₗᵢ[ℂ] Lp ℂ 2 π))
    (a : Z → A₀) {H : D → ℝ} (hν : ν = dg.withDensity (fun g => ENNReal.ofReal (H g)))
    (hH : Measurable H) (hH₀ : ∀ g, 0 ≤ H g)
    (hHc : ∀ z g, (a z,g) ∈ U → ∀ k, (a z,k) ∈ U → H (d (z,g)) = H (d (z,k)))
    (hu : Measurable u) (hψ : Continuous ψ) (hn : ∀ w, 0 ≤ ψ w)
    (hd : Measurable d) (hmap : (m.prod μ).map d = dg)
    (hc : IsCompact U) (ho : IsOpen U) (hi : Function.Injective η)
    (he : IsOpenMap η) (hη : Continuous η) (hv : v ∉ bad)
    (hs : S ⊆ bad) (hF : ∀ j, MeasurableSet (F j)) (hfull : ∀ j ∉ S, F j = univ)
    (hymeas : Measurable y)
    (huc : ∀ z g, (a z,g) ∈ U → ∀ k, (a z,k) ∈ U → u (d (z,g)) = u (d (z,k)))
    (hy : ∀ z g k j, j ≠ v → y (d (z,g)) j = y (d (z,k)) j)
    (hyη : ∀ z g, y (d (z,g)) v = η (a z,g))
    (hT : Continuous (fun p : G × X => T p.1 p.2))
    (hr : ∀ t f, B t (ContinuousMap.toLp 2 π ℂ f) = ContinuousMap.toLp 2 π ℂ (f.comp (T t)))
    (hact : ∀ z g k, T (g⁻¹*k) (x (d (z,g))) = x (d (z,k)))
    (hphase : ∀ t z a, ∃ z', χ z' = χ z ∧ T t (R z a) = R z' (T t a))
    (hcomm : ∀ i ∉ bad, i ≠ v → ∀ F ∈ L i, ∀ t a, T t (F a) = F (T t a))
    (hl : NilLayerAt T R χ (L v) θ f (PadicInt.subring p).toAddSubgroup)
    (hf : Continuous f) (hθ : ∀ x, θ x = 1 ↔ ‖x‖ ≤ 1)
    (hr' : 0 < r) (hn' : 0 < N) (hnp : N ≤ p)
    (hcell : ∀ b : A₀, {g | (b,g) ∈ U}.Nonempty →
      RelativeCells μ {g | (b,g) ∈ U} f r N) :
    SliceAt π x y (nilWindow (ν.restrict (y ⁻¹' Set.pi univ F)) u ψ)
      R χ L bad (relativeRate N) v (η '' U) := by
  have hm := relative_rectangle_preimage (y := y) hF hfull
    (fun j => (measurable_pi_apply j).comp hymeas)
  have hvS : v ∉ S := fun h => hv (hs h)
  refine sliceAt_of_relative B a (relative_indicator_density hν hm)
    (relative_indicator_measurable hm hH) (relative_indicator_nonneg F y hH₀)
    (relative_indicator_slice hfull hvS hHc hy) hu hψ hn hd hmap hc ho hi he hη hv
    (relative_rate hn').1.le huc hy hyη hT hr hact hphase hcomm ?_
  intro b hne
  obtain ⟨hcb,hob⟩ := relative_slice_compact_open hc ho b
  exact relative_cells_square B hr hT hcb hob hl hf hθ hr' hn' hnp (hcell b hne) hne

end Manin
