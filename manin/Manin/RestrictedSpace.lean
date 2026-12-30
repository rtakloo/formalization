import Manin.ReferenceSets
import Mathlib.MeasureTheory.Measure.Restrict

/-! §3. The restricted product as a measurable subtype of the unrestricted
product, and transfer of its finite cylinder marginals. -/

namespace Manin

open Filter MeasureTheory

variable {X : ℕ → Type*}

/-- Coordinates lie in the specified reference sets at almost all places. -/
def restrictedSpace (S : ∀ i, Set (X i)) : Set (∀ i, X i) :=
  {x | ∀ᶠ i in atTop, x i ∈ S i}

theorem restrictedSpace_eq_iUnion (S : ∀ i, Set (X i)) :
    restrictedSpace S = ⋃ n, referenceCylinder (fun i (x : ∀ i, X i) => x i) S n := by
  ext x
  rw [Set.mem_iUnion]
  exact eventually_atTop

variable [∀ i, MeasurableSpace (X i)] {S : ∀ i, Set (X i)}

theorem measurableSet_restrictedSpace (hS : ∀ i, MeasurableSet (S i)) :
    MeasurableSet (restrictedSpace S) := by
  rw [restrictedSpace_eq_iUnion]
  exact MeasurableSet.iUnion (measurableSet_referenceCylinder measurable_pi_apply hS)

/-- Each cylinder lies inside the restricted space, so the ambient measure
can be arbitrary outside that space. -/
theorem restricted_marginal (hS : ∀ i, MeasurableSet (S i)) (M : Measure (∀ i, X i)) (n : ℕ) :
    ((M.comap ((↑) : ↥(restrictedSpace S) → (∀ i, X i))).restrict
      (referenceCylinder (fun i (x : ↥(restrictedSpace S)) => x.val i) S n)).map
      (fun x (i : Fin n) => x.val i) =
    (M.restrict (referenceCylinder (fun i (x : ∀ i, X i) => x i) S n)).map
      (fun x (i : Fin n) => x i) := by
  let c : ↥(restrictedSpace S) → (∀ i, X i) := Subtype.val
  let C := referenceCylinder (fun i (x : ∀ i, X i) => x i) S n
  let proj := fun (x : ∀ i, X i) (i : Fin n) => x i
  have hC : MeasurableSet C := measurableSet_referenceCylinder measurable_pi_apply hS n
  have hsub : C ⊆ restrictedSpace S := fun _ hx => eventually_atTop.mpr ⟨n, hx⟩
  have hproj : Measurable proj := measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  have hc : Measurable c := measurable_subtype_coe
  have hm : (M.comap c).map c = M.restrict (restrictedSpace S) :=
    map_comap_subtype_coe (measurableSet_restrictedSpace hS) M
  change ((M.comap c).restrict (c ⁻¹' C)).map (proj ∘ c) = (M.restrict C).map proj
  rw [← Measure.map_map hproj hc, ← Measure.restrict_map hc hC, hm,
    Measure.restrict_restrict_of_subset hsub]

end Manin
