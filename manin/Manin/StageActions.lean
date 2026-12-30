import Manin.LayerSpan
import Manin.UnipotentAverage

/-! Proposition 6.1. Pass from actions on individual layers to
the continuous two-test limit without assuming a density statement. -/

namespace Manin
open MeasureTheory Topology TopologicalSpace Filter

variable {X G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (V : G → X → X) (Level : Subgroup G → Prop)

/-- The local level subgroups are taken in the finite adelic group. -/
def LevelAction : Prop :=
  (∀ U ∈ 𝓝 (1 : G), ∃ K : Subgroup G, Level K ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ U) ∧
  Continuous (Function.uncurry V) ∧ (∀ x, V 1 x = x) ∧
  (∀ k g x, V g (V k x) = V (k*g) x)

/-- The quotient map and compatibility identities needed for a single
central orbit, with a separating family of unitary characters. -/
def CentralAction {Z W H : Type*} [Group Z] [TopologicalSpace Z] [Group H]
    [TopologicalSpace H] (R : Z → X → X) (A : W → X → X) (q : Z →* H) : Prop :=
  (∀ g w x, ∃ u, V g (A w x) = A u (V g x)) ∧
  Continuous (Function.uncurry R) ∧ (∀ x, R 1 x = x) ∧
  (∀ z t x, R t (R z x) = R (z*t) x) ∧ IsQuotientMap q ∧
  (∀ z t, q z = q t → ∀ x, ∃ w, R z x = A w (R t x)) ∧
  (∀ z w x, ∃ u, R z (A w x) = A u (R z x)) ∧
  (∀ z g x, ∃ u, R z (V g x) = A u (V g (R z x))) ∧
  (∀ g h : H, g ≠ h → ∃ f ∈ phaseCharacters H, f g ≠ f h)

variable [CompactSpace X]

theorem span_of_centralAction {Z W H : Type*} [Group Z] [TopologicalSpace Z] [Group H]
    [TopologicalSpace H] [CompactSpace H] [T2Space H] [IsTopologicalGroup H]
    [SecondCountableTopology H] {R : Z → X → X} {A : W → X → X} {q : Z →* H}
    (hlev : LevelAction V Level) (hact : CentralAction V R A q) :
    stageInvariant A ⊆ closure (Submodule.span ℂ
      (stageInvariant R ∪ centralGenerators R A V Level q) : Set C(X,ℂ)) := by
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  let σ := Measure.haarMeasure (⊤ : PositiveCompacts H)
  letI : IsProbabilityMeasure σ := ⟨Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts H))⟩
  obtain ⟨hl,hV,hv,hm⟩ := hlev
  obtain ⟨hn,hc,hr,hp,hq,hs,hn',hcomm,hsep⟩ := hact
  exact central_stage_span σ hl hV hv hm hn hc hr hp hq hs hn' hcomm hsep

variable {ι J D : Type*} {Y : ι → Type*}
    [∀ v, TopologicalSpace (Y v)] [∀ v, MeasurableSpace (Y v)]
    [MeasurableSpace X] [MeasurableSpace D] [BorelSpace X]
    (m : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (m v)]
    {π : Measure X} [IsProbabilityMeasure π] [π.IsOpenPosMeasure]
    {x : D → X} {y : D → (∀ v, Y v)}
    {ν : J → Measure D} [∀ i, IsFiniteMeasure (ν i)] {l : Filter J} {c : ℝ}
    [∀ v, CompactSpace (Y v)] [∀ v, T2Space (Y v)] [OpensMeasurableSpace (∀ v, Y v)]

theorem averaging_of_centralActions {Z H : ℕ → Type*}
    [∀ n, Group (Z n)] [∀ n, TopologicalSpace (Z n)]
    [∀ n, Group (H n)] [∀ n, TopologicalSpace (H n)] [∀ n, IsTopologicalGroup (H n)]
    [∀ n, CompactSpace (H n)] [∀ n, T2Space (H n)] [∀ n, SecondCountableTopology (H n)]
    (R : ∀ n, Z n → X → X) (q : ∀ n, Z n →* H n) {d : ℕ}
    (hx : Measurable x) (hy : Measurable y) (hc : 0 ≤ c) (hs : ScalarStageTests m y ν l c)
    (htrans : ∀ w z, ∃ g, R 0 g w = z) (hlast : ∀ g w, R d g w = w)
    (hR : ∀ n < d, ∀ g, MeasurePreserving (R n g) π π)
    (hlev : LevelAction V Level)
    (hact : ∀ n < d, CentralAction V (R n) (R (n+1)) (q n))
    (hph : ∀ n < d, ∀ K ∈ centralGenerators (R n) (R (n+1)) V Level (q n),
      PhaseSlices m π x y ν (R n) K)
    {K : X → ℂ} {h : (∀ v, Y v) → ℂ} (hK : Continuous K) (hh : Continuous h) :
    Tendsto (fun i => ∫ u, K (x u) * h (y u) ∂ν i) l
      (𝓝 ((c : ℂ) * (∫ w, K w ∂π) * (∫ a, h a ∂Measure.infinitePi m))) :=
  averaging_of_phase_slices m R
    (fun n => centralGenerators (R n) (R (n+1)) V Level (q n))
    hx hy hc hs htrans hlast hR
    (fun n hn => span_of_centralAction V Level hlev (hact n hn)) hph hK hh

end Manin
