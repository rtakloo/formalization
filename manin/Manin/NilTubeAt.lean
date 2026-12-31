import Manin.SliceChart

/-! §6. Collect the unweighted Haar and action identities at one active
place, independently of the scalar test and the translating window. -/
namespace Manin
open MeasureTheory ProbabilityTheory Set Topology

variable {D W ι X C : Type*} {Y : ι → Type*} {G : Type}
    [MeasurableSpace D] [MeasurableSpace G]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [BorelSpace G] [MeasurableMul G] {dg : Measure D}
    {π : Measure X} [IsProbabilityMeasure π] [π.IsOpenPosMeasure]
    [∀ v, TopologicalSpace (Y v)] [∀ v, CompactSpace (Y v)] [∀ v, T2Space (Y v)]
    {κ : W →L[ℝ] ℝ} {u : D → W} {ψ : W → ℝ} {U : Set G}
    {x : D → X} {y : D → (∀ v, Y v)} {v : ι} {η : G → Y v}
    {R : C → X → X} {χ : C → ℂ} {L : ι → Set (X → X)}
    {bad : Finset ι} {ρ : ℝ} {ν : Measure D}

def NilTubeAt (dg : Measure D) (π : Measure X) [IsProbabilityMeasure π]
    (x : D → X) (y : D → (∀ v, Y v)) (u : D → W) (R : C → X → X)
    (χ : C → ℂ) (L : ι → Set (X → X)) (bad : Finset ι) (ρ : ℝ)
    (v : ι) (η : G → Y v) (U : Set G) : Prop :=
  ∃ (Z : Type) (_ : MeasurableSpace Z) (m : Measure Z) (μ : Measure G)
    (d : Z × G → D) (T : G → C(X,X)) (B : G →* (Lp ℂ 2 π ≃ₗᵢ[ℂ] Lp ℂ 2 π)),
    SFinite m ∧ SFinite μ ∧ μ.IsHaarMeasure ∧ Measurable d ∧ (m.prod μ).map d = dg ∧
    IsCompact U ∧ IsOpen U ∧
    (∀ z, ∀ g ∈ U, ∀ k ∈ U, u (d (z,g)) = u (d (z,k))) ∧
    (∀ z g k j, j ≠ v → y (d (z,g)) j = y (d (z,k)) j) ∧
    (∀ z g, y (d (z,g)) v = η g) ∧
    Continuous (fun p : G × X => T p.1 p.2) ∧
    (∀ t f, B t (ContinuousMap.toLp 2 π ℂ f) = ContinuousMap.toLp 2 π ℂ (f.comp (T t))) ∧
    (∀ z g k, T (g⁻¹*k) (x (d (z,g))) = x (d (z,k))) ∧
    (∀ t z a, ∃ z', χ z' = χ z ∧ T t (R z a) = R z' (T t a)) ∧
    (∀ i ∉ bad, i ≠ v → ∀ F ∈ L i, ∀ t a, T t (F a) = F (T t a)) ∧
    (U.Nonempty → ∀ f : C(X,ℂ), (∀ z a, f (R z a) = χ z * f a) → sliceLevel L v f →
      ‖∫ t, B t (ContinuousMap.toLp 2 π ℂ f) ∂cond μ U‖ ^ 2 ≤
        ‖ContinuousMap.toLp 2 π ℂ f‖ ^ 2 * ρ ^ 2)

theorem sliceAt_of_nilTubeAt
    (hν : ν = dg.withDensity (fun g => ENNReal.ofReal (Real.exp (-κ (u g)))))
    (hu : Measurable u) (hψ : Continuous ψ) (hn : ∀ w, 0 ≤ ψ w)
    (hη : IsOpenEmbedding η) (hv : v ∉ bad) (hρ : 0 ≤ ρ)
    (h : NilTubeAt dg π x y u R χ L bad ρ v η U) :
    SliceAt π x y (nilWindow ν u ψ) R χ L bad ρ v (η '' U) := by
  obtain ⟨Z,_,m,μ,d,T,B,hm,hμ,hh,hd,hmap,hc,ho,huc,hy,hyη,hT,hr,hact,hphase,hcomm,hsq⟩ := h
  exact sliceAt_of_tube B hν hu hψ hn hd hmap hc ho hη.injective hη.isOpenMap hη.continuous
    hv hρ huc hy hyη hT hr hact hphase hcomm hsq

end Manin
