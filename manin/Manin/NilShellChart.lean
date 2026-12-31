import Manin.NilTubeAt
import Manin.NilOperator

/-! §6. Obtain the single-place input for the split tubes from
the two cases of the local scalar bounds. -/
namespace Manin
open MeasureTheory ProbabilityTheory Set Topology

variable {D W ι X C : Type*} {Y : ι → Type*} {G : Type}
    [MeasurableSpace D] [MeasurableSpace G]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [Group G] [TopologicalSpace G] [SecondCountableTopology G]
    [BorelSpace G] {dg : Measure D}
    {π : Measure X} [IsProbabilityMeasure π]
    {u : D → W} {U : Set G}
    {x : D → X} {y : D → (∀ v, Y v)} {v : ι} {η : G → Y v}
    {R : C → X → X} {χ : C → ℂ} {L : ι → Set (X → X)}
    {bad : Finset ι}

theorem nil_tube_of_shell_action {Z : Type} [MeasurableSpace Z]
    {m : Measure Z} {μ : Measure G} [SFinite m] [SFinite μ] [μ.IsHaarMeasure]
    {d : Z × G → D} {T : G → C(X,X)}
    (B : G →* (Lp ℂ 2 π ≃ₗᵢ[ℂ] Lp ℂ 2 π))
    (hd : Measurable d) (hmap : (m.prod μ).map d = dg)
    (hc : IsCompact U) (ho : IsOpen U)
    (huc : ∀ z, ∀ g ∈ U, ∀ k ∈ U, u (d (z,g)) = u (d (z,k)))
    (hy : ∀ z g k j, j ≠ v → y (d (z,g)) j = y (d (z,k)) j)
    (hyη : ∀ z g, y (d (z,g)) v = η g)
    (hT : Continuous (fun p : G × X => T p.1 p.2))
    (hr : ∀ t f, B t (ContinuousMap.toLp 2 π ℂ f) = ContinuousMap.toLp 2 π ℂ (f.comp (T t)))
    (hact : ∀ z g k, T (g⁻¹*k) (x (d (z,g))) = x (d (z,k)))
    (hphase : ∀ t z a, ∃ z', χ z' = χ z ∧ T t (R z a) = R z' (T t a))
    (hcomm : ∀ i ∉ bad, i ≠ v → ∀ F ∈ L i, ∀ t a, T t (F a) = F (T t a))
    (hs : NilShellAction T R χ (L v) μ U) :
    NilTubeAt dg π x y u R χ L bad (1 / 2) v η U :=
  ⟨Z,inferInstance,m,μ,d,T,B,inferInstance,inferInstance,inferInstance,hd,hmap,hc,ho,
    huc,hy,hyη,hT,hr,hact,hphase,hcomm,nil_operator_of_shell B hr hT hc ho hs⟩

end Manin
