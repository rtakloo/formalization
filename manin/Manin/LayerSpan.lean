import Manin.CentralOrbit
import Manin.CentralSpan
import Manin.FiniteLevel

/-! Proposition 6.1, Step 1. Finite-level averaging followed by
character projection gives the closed-span condition at one stage. -/

namespace Manin
open MeasureTheory Topology

variable {G H Z W X : Type*} [Group G] [Group H] [Group Z]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Z]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace H] [CompactSpace H]
    [T2Space H] [MeasurableSpace H] [OpensMeasurableSpace H] [MeasurableMul H]
    (σ : Measure H) [IsFiniteMeasure σ] [σ.IsOpenPosMeasure] [σ.IsMulLeftInvariant]
    {R : Z → X → X} {A : W → X → X} {V : G → X → X} {Level : Subgroup G → Prop}
    {q : Z →* H}

include σ in
theorem central_stage_span
    (hLevel : ∀ U ∈ 𝓝 (1 : G), ∃ K : Subgroup G, Level K ∧ IsCompact (K : Set G) ∧
      (K : Set G) ⊆ U)
    (hV : Continuous (Function.uncurry V)) (hv : ∀ x, V 1 x = x)
    (hvprod : ∀ k g x, V g (V k x) = V (k*g) x)
    (hvnorm : ∀ g w x, ∃ u, V g (A w x) = A u (V g x))
    (hc : Continuous (Function.uncurry R)) (hr : ∀ x, R 1 x = x)
    (hmul : ∀ z t x, R t (R z x) = R (z*t) x)
    (hq : IsQuotientMap q)
    (hs : ∀ z t, q z = q t → ∀ x, ∃ w, R z x = A w (R t x))
    (hn : ∀ z w x, ∃ u, R z (A w x) = A u (R z x))
    (hcomm : ∀ z g x, ∃ u, R z (V g x) = A u (V g (R z x)))
    (hsep : ∀ g h : H, g ≠ h → ∃ f ∈ phaseCharacters H, f g ≠ f h) :
    stageInvariant A ⊆ closure (Submodule.span ℂ
      (stageInvariant R ∪ centralGenerators R A V Level q) : Set C(X,ℂ)) := by
  intro f hf
  rw [← closure_closure]
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨K,hK,_,F,happrox,hfix,hprev⟩ :=
    exists_finite_level_of_action (f := f) hLevel hV hv hvprod hvnorm hf hε
  obtain ⟨Φ,hΦ,h1,hR,hA,hV'⟩ := exists_central_orbit (f := F) (S := (K : Set G))
    hc hr hmul hq hs hn hcomm hprev hfix
  have hm := central_orbit_mem_span_closure σ hK hΦ hsep hR hA hV'
  rw [h1] at hm
  exact ⟨F,hm,by rwa [dist_comm,dist_eq_norm]⟩

end Manin
