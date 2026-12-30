import Manin.FourierApproximation
import Manin.FourierProject
import Manin.StageInduction

/-! Proposition 6.1, Step 1. The full subgroup acts on X. Its compact
quotient parametrizes the orbit only on functions fixed at the next level. -/

namespace Manin
open MeasureTheory Filter Topology
open scoped ComplexConjugate

variable {G H Z W X : Type*} [Group G] [Group H] [TopologicalSpace H]
    [TopologicalSpace X] [CompactSpace X]

/-- The weight f produces the conjugate phase on the full subgroup.
Finite-level and next-stage invariance are retained. -/
noncomputable def centralGenerators (R : Z → X → X) (A : W → X → X)
    (V : G → X → X) (Level : Subgroup G → Prop) (q : Z → H) : Set C(X,ℂ) :=
  {F | F ≠ 0 ∧ F ∈ stageInvariant A ∧
    (∃ K, Level K ∧ ∀ k ∈ K, ∀ x, F (V k x) = F x) ∧
    ∃ f ∈ phaseCharacters H, (∃ z, conj (f (q z)) ≠ 1) ∧
      ∀ z x, F (R z x) = conj (f (q z)) * F x}

variable [CompactSpace H] [T2Space H] [MeasurableSpace H] [OpensMeasurableSpace H]
    [MeasurableMul H] (σ : Measure H) [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    [σ.IsMulLeftInvariant] {R : Z → X → X} {A : W → X → X}
    {V : G → X → X} {Level : Subgroup G → Prop} {q : Z → H}
    {K : Subgroup G} {Φ : H → C(X,ℂ)}

omit [T2Space H] [σ.IsOpenPosMeasure] in
theorem central_projection_mem_span (hK : Level K) (hΦ : Continuous Φ)
    (hR : ∀ z h x, Φ h (R z x) = Φ (q z * h) x)
    (hA : ∀ h w x, Φ h (A w x) = Φ h x)
    (hV : ∀ h k, k ∈ K → ∀ x, Φ h (V k x) = Φ h x)
    (f : C(H,ℂ)) (hf : f ∈ phaseCharacters H) :
    (∫ h, f h • Φ h ∂σ) ∈
      Submodule.span ℂ (stageInvariant R ∪ centralGenerators R A V Level q) := by
  let χ : H →* ℂ := ⟨⟨f,hf.1⟩,hf.2.1⟩
  have hc : Continuous χ := f.continuous
  let F := fourierProject σ χ Φ
  change F ∈ _
  by_cases hF : F = 0
  · rw [hF]
    exact Submodule.zero_mem _
  have he (z x) : F (R z x) = conj (f (q z)) * F x :=
    fourierProject_translate σ hc hΦ hf.2.2 (q z) (R z) (fun h => hR z h) x
  apply Submodule.subset_span
  by_cases hn : ∃ z, conj (f (q z)) ≠ 1
  · right
    refine ⟨hF,fun w x => ?_,⟨K,hK,fun k hk x => ?_⟩,f,hf,hn,he⟩
    · exact fourierProject_invariant σ hc hΦ (U := A w) (fun h => hA h w) x
    · exact fourierProject_invariant σ hc hΦ (U := V k) (fun h => hV h k hk) x
  · left
    push_neg at hn
    intro z x
    rw [he,hn,one_mul]

include σ in
theorem central_orbit_mem_span_closure (hK : Level K) (hΦ : Continuous Φ)
    (hsep : ∀ g h : H, g ≠ h → ∃ f ∈ phaseCharacters H, f g ≠ f h)
    (hR : ∀ z h x, Φ h (R z x) = Φ (q z * h) x)
    (hA : ∀ h w x, Φ h (A w x) = Φ h x)
    (hV : ∀ h k, k ∈ K → ∀ x, Φ h (V k x) = Φ h x) :
    Φ 1 ∈ closure (Submodule.span ℂ (stageInvariant R ∪ centralGenerators R A V Level q)
      : Set C(X,ℂ)) :=
  orbit_mem_fourier_closure σ hΦ hsep (central_projection_mem_span σ hK hΦ hR hA hV)

end Manin
