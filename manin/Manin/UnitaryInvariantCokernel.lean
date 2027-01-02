import Mathlib.Algebra.Exact
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RepresentationTheory.GroupCohomology.LowDegree

/-! §§1 and 7 (v1 lines 867–877 and 2407–2410). The connecting map for
an exact sequence of integral representations identifies the cokernel on
invariants with first cohomology when the middle representation has trivial
first cohomology. The Picard and Galois cohomology comparisons are separate. -/

namespace Manin

open CategoryTheory groupCohomology

variable {G : Type} [Group G] {M D P : Rep ℤ G}

private theorem action_mul_apply {k : Type} [CommRing k] (A : Rep k G) (g t : G) (d : A) :
    A.ρ (g * t) d = A.ρ g (A.ρ t d) := by
  rw [map_mul, Module.End.mul_apply]

/-- The map on invariants with the canonical integral module structure. -/
noncomputable def unitary_invariants_map (q : D ⟶ P) : H0 D →ₗ[ℤ] H0 P :=
  (AddMonoidHom.mk' ((Rep.invariantsFunctor ℤ G).map q)
    (map_add ((Rep.invariantsFunctor ℤ G).map q).hom)).toIntLinearMap

/-- The difference of a lift and its translate belongs to the image of the
first map. Injectivity transfers the cocycle identity to that preimage. -/
private theorem invariant_lift_cocycle (i : M ⟶ D) (q : D ⟶ P)
    (hi : Function.Injective i.hom) (hex : Function.Exact i.hom q.hom)
    (d : D) (hd : ∀ g, P.ρ g (q.hom d) = q.hom d) :
    ∃ c : oneCocycles M, ∀ g, i.hom (c g) = D.ρ g d - d := by
  have h (g : G) : ∃ m : M, i.hom m = D.ρ g d - d := by
    apply (hex _).mp
    rw [map_sub, Rep.hom_comm_apply, hd g, sub_self]
  choose c hc using h
  refine ⟨⟨c, (mem_oneCocycles_iff c).mpr ?_⟩, hc⟩
  intro g t
  apply hi
  rw [map_add, Rep.hom_comm_apply, hc, hc, hc, action_mul_apply, map_sub]
  abel

/-- Two lifts of the same vector differ by an element of the image of the
first map. The resulting cocycles therefore have the same class. -/
private theorem invariant_lift_class (i : M ⟶ D) (q : D ⟶ P)
    (hi : Function.Injective i.hom) (hex : Function.Exact i.hom q.hom)
    {d e : D} (hde : q.hom d = q.hom e) {c b : oneCocycles M}
    (hc : ∀ g, i.hom (c g) = D.ρ g d - d) (hb : ∀ g, i.hom (b g) = D.ρ g e - e) :
    H1π M c = H1π M b := by
  obtain ⟨m, hm⟩ := (hex (d - e)).mp (by rw [map_sub, sub_eq_zero, hde])
  change (H1π M).hom c = (H1π M).hom b
  rw [← sub_eq_zero, ← map_sub]
  apply (H1π_eq_zero_iff (c - b)).mpr
  refine ⟨m, ?_⟩
  funext g
  change M.ρ g m - m = c g - b g
  apply hi
  rw [map_sub, Rep.hom_comm_apply, hm, map_sub, map_sub, hc, hb]
  abel

/-- The connecting homomorphism sends a fixed vector to the class of the
cocycle obtained from any lift. Its kernel is the image of the fixed vectors
in the middle representation, and it is surjective if that representation
has trivial first cohomology. -/
theorem unitary_invariant_cokernel_equiv_apply (i : M ⟶ D) (q : D ⟶ P)
    (hi : Function.Injective i.hom) (hq : Function.Surjective q.hom)
    (hex : Function.Exact i.hom q.hom)
    (hD : Subsingleton (H1 D)) :
    ∃ e : (H0 P ⧸ LinearMap.range (unitary_invariants_map q)) ≃ₗ[ℤ] H1 M,
      ∀ (p : H0 P) (d : D) (c : oneCocycles M), q.hom d = p.val →
        (∀ g, i.hom (c g) = D.ρ g d - d) → e (Submodule.Quotient.mk p) = H1π M c := by
  have lifts (p : H0 P) : ∃ d : D, q.hom d = p.val := hq p.val
  choose d hd using lifts
  have cocycles (p : H0 P) :
      ∃ c : oneCocycles M, ∀ g, i.hom (c g) = D.ρ g (d p) - d p :=
    invariant_lift_cocycle i q hi hex (d p) (by rw [hd]; exact p.property)
  choose c hc using cocycles
  have class_eq (p : H0 P) (e : D) (he : q.hom e = p.val) (b : oneCocycles M)
      (hb : ∀ g, i.hom (b g) = D.ρ g e - e) : H1π M (c p) = H1π M b :=
    invariant_lift_class i q hi hex ((hd p).trans he.symm) (hc p) hb
  let connect : H0 P →+ H1 M :=
    { toFun := fun p ↦ H1π M (c p)
      map_add' := fun p r ↦ by
        change H1π M (c (p + r)) = (H1π M).hom (c p) + (H1π M).hom (c r)
        rw [← map_add]
        apply class_eq _ (d p + d r) (by rw [map_add, hd, hd]; rfl)
        intro g
        change i.hom (c p g + c r g) = _
        rw [map_add, hc, hc, map_add, add_sub_add_comm]
      map_zero' := by
        rw [class_eq 0 0 (map_zero q.hom.hom) 0]
        · exact map_zero (H1π M).hom
        · intro g
          change i.hom 0 = _
          rw [map_zero, map_zero, sub_self] }
  let δ := connect.toIntLinearMap
  have ker_eq : LinearMap.range (unitary_invariants_map q) = LinearMap.ker δ := by
    apply Submodule.ext
    intro p
    rw [LinearMap.mem_ker]
    change _ ↔ H1π M (c p) = 0
    constructor
    · rintro ⟨e, he⟩
      have he' : q.hom e.val = p.val := congrArg Subtype.val he
      rw [class_eq p e.val he' 0]
      · exact map_zero (H1π M).hom
      · intro g
        change i.hom 0 = _
        rw [map_zero, e.property g, sub_self]
    · intro hp
      obtain ⟨m, hm⟩ := (H1π_eq_zero_iff _).mp hp
      have hfix : ∀ g, D.ρ g (d p - i.hom m) = d p - i.hom m := by
        intro g
        have h : M.ρ g m - m = c p g := congrFun hm g
        have h' := congrArg i.hom h
        rw [map_sub, Rep.hom_comm_apply, hc] at h'
        rw [map_sub, ← sub_eq_zero, sub_sub_sub_comm, h', sub_self]
      refine ⟨⟨d p - i.hom m, hfix⟩, Subtype.ext ?_⟩
      have hz := (hex (i.hom m)).mpr ⟨m, rfl⟩
      change q.hom (d p - i.hom m) = p.val
      rw [map_sub, hd, hz, sub_zero]
  have surj : Function.Surjective δ := by
    intro x
    obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective (H1π M)).mp inferInstance x
    change oneCocycles M at b
    let a : oneCocycles D := ⟨fun g ↦ i.hom (b g), (mem_oneCocycles_iff _).mpr fun g t ↦ by
      change i.hom (b.val (g * t)) = D.ρ g (i.hom (b.val t)) + i.hom (b.val g)
      rw [(mem_oneCocycles_iff _).mp b.property g t, map_add, Rep.hom_comm_apply]⟩
    obtain ⟨e, he⟩ := (H1π_eq_zero_iff a).mp (hD.elim _ _)
    have hb (g : G) : i.hom (b g) = D.ρ g e - e := (congrFun he g).symm
    have hfix : ∀ g, P.ρ g (q.hom e) = q.hom e := by
      intro g
      have hz := (hex (i.hom (b g))).mpr ⟨b g, rfl⟩
      rw [← Rep.hom_comm_apply, ← sub_eq_zero, ← map_sub, ← hb]
      exact hz
    exact ⟨⟨q.hom e, hfix⟩, class_eq _ e rfl b hb⟩
  refine ⟨(Submodule.quotEquivOfEq _ _ ker_eq).trans (δ.quotKerEquivOfSurjective surj), ?_⟩
  intro p e b he hb
  exact class_eq p e he b hb

/-- The invariant cokernel of the second map is isomorphic to the first
cohomology of the kernel representation. -/
theorem unitary_invariant_cokernel_equiv (i : M ⟶ D) (q : D ⟶ P)
    (hi : Function.Injective i.hom) (hq : Function.Surjective q.hom)
    (hex : Function.Exact i.hom q.hom)
    (hD : Subsingleton (H1 D)) :
    Nonempty ((H0 P ⧸ LinearMap.range (unitary_invariants_map q)) ≃ₗ[ℤ] H1 M) :=
  ⟨(unitary_invariant_cokernel_equiv_apply i q hi hq hex hD).choose⟩

end Manin
