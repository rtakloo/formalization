import Manin.ProductDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! §3, Proposition 3.1. Multiply a finite product of coordinate tests
by a product of local phases, using one measurable weight per place. -/

namespace Manin

variable {Ω : Type*} {X : Ω → Type*} [∀ v, MeasurableSpace (X v)]

/-- The two products may have overlapping index sets. Extending each by one
gives a representation on every common finite superset. -/
theorem exists_product_weights_on {s t u : Finset Ω} (hs : s ⊆ u) (ht : t ⊆ u)
    {f g : ∀ v, X v → ℂ} (hf : ∀ v ∈ s, Measurable (f v)) (hg : ∀ v ∈ t, Measurable (g v)) :
    ∃ ψ : ∀ v, X v → ℂ, (∀ v ∈ u, Measurable (ψ v)) ∧ (∀ v ∉ u, ∀ y, ψ v y = 1) ∧
      ∀ x : ∀ v, X v, (∏ v ∈ s, f v (x v)) * (∏ v ∈ t, g v (x v)) = ∏ v ∈ u, ψ v (x v) := by
  classical
  let pad := fun (s : Finset Ω) (f : ∀ v, X v → ℂ) (v : Ω) (y : X v) =>
    if v ∈ s then f v y else 1
  have hm (s : Finset Ω) (f : ∀ v, X v → ℂ) (h : ∀ v ∈ s, Measurable (f v)) (v : Ω) :
      Measurable (pad s f v) := by
    by_cases hv : v ∈ s
    · simpa only [pad, if_pos hv] using h v hv
    · simp only [pad, if_neg hv]
      exact measurable_const
  have hp (s : Finset Ω) (h : s ⊆ u) (f : ∀ v, X v → ℂ) (x : ∀ v, X v) :
      (∏ v ∈ s, f v (x v)) = ∏ v ∈ u, pad s f v (x v) := by
    calc
      _ = ∏ v ∈ s, pad s f v (x v) := Finset.prod_congr rfl fun v hv => by simp [pad, hv]
      _ = _ := Finset.prod_subset h fun v _ hv => by simp [pad, hv]
  refine ⟨fun v y => pad s f v y * pad t g v y, fun v _ => (hm s f hf v).mul (hm t g hg v),
    fun v hv y => ?_, fun x => ?_⟩
  · simp [pad, mt (@hs v) hv, mt (@ht v) hv]
  · rw [Finset.prod_mul_distrib, hp s hs f x, hp t ht g x]

/-- Take the union of the test and phase coordinates. Only the coordinate
identities for r are needed, regardless of the topology on its domain. -/
theorem exists_coordinate_weights {Z : Type*} [TopologicalSpace Z]
    [∀ v, TopologicalSpace (X v)] [∀ v, OpensMeasurableSpace (X v)]
    (p : ∀ v, C(Z, X v)) (r : (∀ v, X v) → Z) (hr : ∀ v x, p v (r x) = x v)
    {e : Z → ℂ} {t : Finset Ω} {g : ∀ v, X v → ℂ}
    (hg : ∀ v ∈ t, Measurable (g v)) (he : ∀ z, e z = ∏ v ∈ t, g v (p v z))
    {f : C(Z, ℂ)} (hf : f ∈ coordinateProducts p) :
    ∃ s : Finset Ω, ∃ ψ : ∀ v, X v → ℂ, (∀ v ∈ s, Measurable (ψ v)) ∧
      (∀ v ∉ s, ∀ y, ψ v y = 1) ∧ ∀ x, f (r x) * e (r x) = ∏ v ∈ s, ψ v (x v) := by
  classical
  obtain ⟨s,F,hF⟩ := hf
  obtain ⟨ψ,hm,h1,hψ⟩ := exists_product_weights_on (u := s ∪ t)
    (f := fun v => F v) Finset.subset_union_left Finset.subset_union_right
    (fun v _ => (F v).continuous.measurable) hg
  refine ⟨s ∪ t,ψ,hm,h1,fun x => ?_⟩
  simp_rw [hF, he, hr]
  exact hψ x

end Manin
