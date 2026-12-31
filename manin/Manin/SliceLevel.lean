import Manin.CentralSpan
import Manin.SliceAdmissible

/-! Proposition 6.1, Step 2. A central generator supplies both the compact
character and invariance at every place outside a finite set. -/

namespace Manin
open Filter
open scoped ComplexConjugate

variable {ι G H Z W X : Type*} [Group G] [Group H] [TopologicalSpace H]
    [TopologicalSpace X] {R : Z → X → X} {A : W → X → X}
    {V : G → X → X} {Level : Subgroup G → Prop} {q : Z → H}
    {L : ι → Set (X → X)} {K : C(X,ℂ)}

theorem sliceLevel_of_centralGenerator
    (hL : ∀ U, Level U → ∀ᶠ i in cofinite, ∀ F ∈ L i, ∃ g ∈ U, F = V g)
    (hK : K ∈ centralGenerators R A V Level q) :
    ∃ f ∈ phaseCharacters H, (∀ z, ‖conj (f (q z))‖ = 1) ∧
      (∃ z, conj (f (q z)) ≠ 1) ∧ (∀ z w, K (R z w) = conj (f (q z)) * K w) ∧
      ∃ bad : Finset ι, ∀ i ∉ bad, sliceLevel L i K := by
  obtain ⟨_, _, ⟨U, hU, hinv⟩, f, hf, hn, he⟩ := hK
  refine ⟨f, hf, fun z => (Complex.norm_conj _).trans (hf.2.2 _), hn, he, ?_⟩
  have hl : ∀ᶠ i in cofinite, sliceLevel L i K := by
    filter_upwards [hL U hU] with i hi
    intro F hF
    obtain ⟨g, hg, rfl⟩ := hi F hF
    exact hinv g hg
  have hb := eventually_cofinite.mp hl
  exact ⟨hb.toFinset, fun i hi => Classical.byContradiction fun h => hi (hb.mem_toFinset.mpr h)⟩

theorem sliceLevel_of_centralGenerator_extend
    (hL : ∀ U, Level U → ∀ᶠ i in cofinite, ∀ F ∈ L i, ∃ g ∈ U, F = V g)
    (hK : K ∈ centralGenerators R A V Level q) (b₀ : Finset ι) :
    ∃ f ∈ phaseCharacters H, (∀ z, ‖conj (f (q z))‖ = 1) ∧
      (∃ z, conj (f (q z)) ≠ 1) ∧ (∀ z w, K (R z w) = conj (f (q z)) * K w) ∧
      ∃ bad : Finset ι, b₀ ⊆ bad ∧ ∀ i ∉ bad, sliceLevel L i K := by
  classical
  obtain ⟨f, hf, hu, hn, he, bad, hl⟩ := sliceLevel_of_centralGenerator hL hK
  exact ⟨f, hf, hu, hn, he, b₀ ∪ bad, Finset.subset_union_left,
    fun i hi => hl i (fun h => hi (Finset.mem_union_right _ h))⟩

end Manin
