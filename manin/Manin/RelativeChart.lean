import Manin.RelativeOperator
import Manin.SliceChart

/-! Proposition 9.2. In the chart the parameter a is held fixed while
averaging over all n in its slice. H may include a clopen restriction. -/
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
    {bad : Finset ι} {ρ : ℝ} {ν : Measure D}

theorem sliceAt_of_relative (B : G →* (Lp ℂ 2 π ≃ₗᵢ[ℂ] Lp ℂ 2 π))
    (a : Z → A₀) {H : D → ℝ} (hν : ν = dg.withDensity (fun g => ENNReal.ofReal (H g)))
    (hH : Measurable H) (hH₀ : ∀ g, 0 ≤ H g)
    (hHc : ∀ z g, (a z,g) ∈ U → ∀ k, (a z,k) ∈ U → H (d (z,g)) = H (d (z,k)))
    (hu : Measurable u) (hψ : Continuous ψ) (hn : ∀ w, 0 ≤ ψ w)
    (hd : Measurable d) (hmap : (m.prod μ).map d = dg)
    (hc : IsCompact U) (ho : IsOpen U) (hi : Function.Injective η)
    (he : IsOpenMap η) (hη : Continuous η) (hv : v ∉ bad) (hρ : 0 ≤ ρ)
    (huc : ∀ z g, (a z,g) ∈ U → ∀ k, (a z,k) ∈ U → u (d (z,g)) = u (d (z,k)))
    (hy : ∀ z g k j, j ≠ v → y (d (z,g)) j = y (d (z,k)) j)
    (hyη : ∀ z g, y (d (z,g)) v = η (a z,g))
    (hT : Continuous (fun p : G × X => T p.1 p.2))
    (hr : ∀ t f, B t (ContinuousMap.toLp 2 π ℂ f) = ContinuousMap.toLp 2 π ℂ (f.comp (T t)))
    (hact : ∀ z g k, T (g⁻¹*k) (x (d (z,g))) = x (d (z,k)))
    (hphase : ∀ t z a, ∃ z', χ z' = χ z ∧ T t (R z a) = R z' (T t a))
    (hcomm : ∀ i ∉ bad, i ≠ v → ∀ F ∈ L i, ∀ t a, T t (F a) = F (T t a))
    (hsq : ∀ b : A₀, {g | (b,g) ∈ U}.Nonempty → ∀ f : C(X,ℂ), (∀ z a, f (R z a) = χ z * f a) → sliceLevel L v f →
      ‖∫ t, B t (ContinuousMap.toLp 2 π ℂ f) ∂cond μ {g | (b,g) ∈ U}‖ ^ 2 ≤
        ‖ContinuousMap.toLp 2 π ℂ f‖ ^ 2 * ρ ^ 2) :
    SliceAt π x y (nilWindow ν u ψ) R χ L bad ρ v (η '' U) := by
  obtain ⟨A,hA,hout,hf,hstep⟩ := exists_relative_operator B hc ho hi he hη hv hρ hT hr hphase hcomm hsq
  refine ⟨A,hA,hstep,fun F hF t => ?_⟩
  subst ν
  have hs (z : Z) := relative_slice_compact_open hc ho (a z)
  refine sliceSplit_of_window (U := fun z => {g | (a z,g) ∈ U}) hd hmap hH hH₀ hu hψ hn
    (fun z => (hs z).2.measurableSet) (fun z => (hs z).1.measure_lt_top.ne)
    hHc huc hy ?_ t
  intro J _ w hw z g
  rw [hyη,hF]
  constructor
  · intro hg
    have hnot : η (a z,g) ∉ η '' U := by
      rintro ⟨k,hk,heq⟩
      exact hg (show (a z,g) ∈ U from hi heq ▸ hk)
    exact congrFun (hout _ hnot) w
  · intro hg
    obtain ⟨f,rfl,_⟩ := admissible_phase hw
    simp only [hf (a z) g hg, sliceRep_toLp]
    exact (slice_eval_of_action π B (d := fun k => x (d (z,k))) (μ := μ)
      (S := {k | (a z,k) ∈ U}) (g := g) f hT (fun k => hr k f) (hact z g)).2

end Manin
