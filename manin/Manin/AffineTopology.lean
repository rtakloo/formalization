import Mathlib.RingTheory.FiniteType
import Mathlib.Topology.Continuous

/-! §6.2. Openness of a fixed reduction fiber on a finite type affine
chart, using only the topology of individual regular functions. -/

namespace Manin

open Set

variable {O A K k : Type*} [CommRing O] [CommRing A] [CommRing K] [CommRing k]
    {e : O →+* K} {r : O →+* k} {g : A →+* k}

/-- The integral lifts of individual values assemble into a ring map
because the ambient embedding is injective. -/
theorem affine_residue_lift_iff (he : Function.Injective e) (x : A →+* K) :
    (∃ f : A →+* O, e.comp f = x ∧ r.comp f = g) ↔
      ∀ a, x a ∈ e '' {s | r s = g a} := by
  constructor
  · rintro ⟨f, hf, hg⟩ a
    exact ⟨f a, RingHom.congr_fun hg a, RingHom.congr_fun hf a⟩
  · intro h
    have hh (a : A) : ∃ s, r s = g a ∧ e s = x a := h a
    choose F hF₀ h₁ using hh
    let f : A →+* O := {
      toFun := F
      map_zero' := he (by rw [h₁, map_zero, map_zero])
      map_one' := he (by rw [h₁, map_one, map_one])
      map_add' := fun a b => he (by rw [h₁, map_add, map_add, h₁, h₁])
      map_mul' := fun a b => he (by rw [h₁, map_mul, map_mul, h₁, h₁]) }
    exact ⟨f, RingHom.ext h₁, RingHom.ext hF₀⟩

variable {X : Type*} [TopologicalSpace X] [TopologicalSpace K] {x : X → A →+* K}

/-- Closedness needs no finiteness or compatibility hypothesis on the base. -/
theorem isClosed_affine_residue_fiber (he : Function.Injective e)
    (hc : ∀ c, IsClosed (e '' {s | r s = c})) (hx : ∀ a, Continuous (fun t => x t a)) :
    IsClosed {t | ∃ f : A →+* O, e.comp f = x t ∧ r.comp f = g} := by
  simp only [affine_residue_lift_iff he, setOf_forall]
  exact isClosed_iInter fun a => (hc (g a)).preimage (hx a)

/-- Agreement on the constants and a finite generating family suffices
to recover the prescribed residue on the whole chart ring. -/
theorem isOpen_affine_residue_fiber [Algebra O A] [hft : Algebra.FiniteType O A]
    (he : Function.Injective e) (ho : ∀ c, IsOpen (e '' {s | r s = c}))
    (hx : ∀ a, Continuous (fun t => x t a))
    (hO : ∀ t a, x t (algebraMap O A a) = e a)
    (hg : ∀ a, g (algebraMap O A a) = r a) :
    IsOpen {t | ∃ f : A →+* O, e.comp f = x t ∧ r.comp f = g} := by
  obtain ⟨s, hs⟩ := hft.out
  have heq : {t | ∃ f : A →+* O, e.comp f = x t ∧ r.comp f = g} =
      ⋂ a ∈ s, (fun t => x t a) ⁻¹' (e '' {u | r u = g a}) := by
    ext t
    simp only [mem_setOf_eq, affine_residue_lift_iff he, mem_iInter, mem_preimage]
    refine ⟨fun h a _ => h a, ?_⟩
    intro h a
    have ha : a ∈ Algebra.adjoin O (s : Set A) := by rw [hs]; exact Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem a hmem => exact h a hmem
    | algebraMap b => exact ⟨b, (hg b).symm, (hO t b).symm⟩
    | add a b _ _ ha hb =>
      obtain ⟨u, hu, eu⟩ := ha
      obtain ⟨v, hv, ev⟩ := hb
      change r u = g a at hu
      change r v = g b at hv
      exact ⟨u + v, by rw [mem_setOf_eq, map_add, map_add, hu, hv],
        by rw [map_add, map_add, eu, ev]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨u, hu, eu⟩ := ha
      obtain ⟨v, hv, ev⟩ := hb
      change r u = g a at hu
      change r v = g b at hv
      exact ⟨u * v, by rw [mem_setOf_eq, map_mul, map_mul, hu, hv],
        by rw [map_mul, map_mul, eu, ev]⟩
  rw [heq]
  exact isOpen_biInter_finset fun a _ => (ho (g a)).preimage (hx a)

end Manin
