import Manin.SliceTranslate
import Mathlib.Topology.LocallyConstant.Basic

/-! Proposition 6.1, step 2. The clopen labels select slice operators
independently of the representative used on each realized part. -/

namespace Manin
open MeasureTheory Set

variable {G E J Y D : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [TopologicalSpace Y]

/-- The label none is the complement of Ω. A label inside Ω with no
preimage is assigned the zero operator. The conclusion holds even without
compactness of Y or finiteness of the label type. -/
theorem exists_slice_operators (ν : Measure G) [ν.IsMulLeftInvariant]
    (R : G →* (E ≃ₗᵢ[ℂ] E)) (Ω : Set Y) (S : J → Set G) (π : J → G → Y)
    (label : Y → Option D) (hcl : ∀ d, IsClopen {y | label y = d})
    (hΩ : ∀ y, label y = none ↔ y ∉ Ω)
    (hS : ∀ j g, g ∈ S j ↔ π j g ∈ Ω)
    (hsame : ∀ j g k h, g ∈ S j → h ∈ S k → label (π j g) = label (π k h) →
      (fun x => g⁻¹ * x) '' S j = (fun x => h⁻¹ * x) '' S k) :
    ∃ A : Y → E → E, IsLocallyConstant A ∧
      (∀ y ∉ Ω, A y = id) ∧
      (∀ y ∈ Ω, ∀ j g, label (π j g) = label y → ∀ Φ,
        A y Φ = R g⁻¹ (∫ h, R h Φ ∂ProbabilityTheory.cond ν (S j))) ∧
      (∀ y ∈ Ω, A y ≠ 0 → ∃ j g, g ∈ S j ∧ label (π j g) = label y) ∧
      (∀ y ∈ Ω, (¬ ∃ j g, g ∈ S j ∧ label (π j g) = label y) → A y = 0) := by
  classical
  have hex (d : Option D) : ∃ B : E → E,
      (∀ j g, g ∈ S j → label (π j g) = d → ∀ Φ,
        B Φ = R g⁻¹ (∫ h, R h Φ ∂ProbabilityTheory.cond ν (S j))) ∧
      ((¬ ∃ j g, g ∈ S j ∧ label (π j g) = d) → B = 0) := by
    by_cases h : ∃ j g, g ∈ S j ∧ label (π j g) = d
    · obtain ⟨j,g,hg,he⟩ := h
      refine ⟨fun Φ => R g⁻¹ (∫ k, R k Φ ∂ProbabilityTheory.cond ν (S j)),
        ?_, fun hn => (hn ⟨j,g,hg,he⟩).elim⟩
      intro k x hx hd Φ
      exact slice_orbit_independent ν R Φ (hsame j g k x hg hx (he.trans hd.symm))
    · exact ⟨0, fun j g hg he => (h ⟨j,g,hg,he⟩).elim, fun _ => rfl⟩
  choose B hB using hex
  let A := fun y => if label y = none then (id : E → E) else B (label y)
  have hzero (y : Y) (hy : y ∈ Ω) (hn : ¬ ∃ j g, g ∈ S j ∧ label (π j g) = label y) :
      A y = 0 := by
    rw [show A y = B (label y) from if_neg (fun h => (hΩ y).mp h hy)]
    exact (hB _).2 hn
  refine ⟨A, ?_, fun y hy => if_pos ((hΩ y).mpr hy), ?_, ?_, hzero⟩
  · apply (IsLocallyConstant.iff_exists_open A).mpr
    intro y
    refine ⟨{z | label z = label y}, (hcl _).isOpen, rfl, ?_⟩
    intro z hz
    change label z = label y at hz
    simp only [A, hz]
  · intro y hy j g he Φ
    have hne : label y ≠ none := fun h => (hΩ y).mp h hy
    have hg : g ∈ S j := (hS j g).2 (by
      by_contra hn
      exact hne (he.symm.trans ((hΩ _).mpr hn)))
    rw [show A y = B (label y) from if_neg hne]
    exact (hB _).1 j g hg he Φ
  · intro y hy hn
    by_contra he
    exact hn (hzero y hy he)

end Manin
