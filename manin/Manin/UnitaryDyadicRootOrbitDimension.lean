import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Ring.Commute
import Mathlib.FieldTheory.Finite.Basic

namespace Manin

/-- Squares among nonzero elements of a finite field. -/
noncomputable def unitaryNonzeroSquares (F : Type*) [Field F] [Fintype Fˣ] [DecidableEq Fˣ] :
    Finset Fˣ := (Finset.univ : Finset Fˣ).image (fun t => t ^ (2 : ℕ))

/-- A square has at most its two signed square roots. This form avoids a
choice of a generator of the finite field's multiplicative group. -/
theorem unitary_square_image_half
    (F : Type*) [Field F] [Fintype Fˣ] [DecidableEq Fˣ] :
    Fintype.card Fˣ ≤ 2 * (unitaryNonzeroSquares F).card := by
  classical
  let S := unitaryNonzeroSquares F
  have hw (s : S) : ∃ t : Fˣ, t ^ (2 : ℕ) = s.1 := by
    rcases Finset.mem_image.mp (show s.1 ∈ unitaryNonzeroSquares F from s.2) with ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  let root (s : S) : Fˣ := Classical.choose (hw s)
  let decode : Bool × S → Fˣ := fun p =>
    if p.1 then root p.2 else -(root p.2)
  have hsurj : Function.Surjective decode := by
    intro t
    have hs : t ^ (2 : ℕ) ∈ S := by
      exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
    let s : S := ⟨t ^ (2 : ℕ), hs⟩
    have heq : (root s) ^ (2 : ℕ) = t ^ (2 : ℕ) :=
      Classical.choose_spec (hw s)
    rcases (Units.sq_eq_sq_iff_eq_or_eq_neg.mp heq) with h | h
    · exact ⟨(true, s), by simpa [decode] using h⟩
    · exact ⟨(false, s), by simpa [decode] using congrArg Neg.neg h⟩
  have hc := Fintype.card_le_of_surjective decode hsurj
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] using hc

end Manin

namespace Manin

/-- For a finite field of cardinality `q`, there are at least `(q-1)/2`
distinct nonzero square scalars. The bound also holds in characteristic two. -/
theorem unitary_finite_field_square_image_half
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [DecidableEq Fˣ] :
    Fintype.card F - 1 ≤ 2 * (unitaryNonzeroSquares F).card := by
  rw [← Fintype.card_units F]
  exact unitary_square_image_half F

/-- A nonzero additive character separates different scalar parameters,
and hence separates different square parameters. -/
theorem unitary_nontrivial_add_character_scaling_injective
    {F A : Type*} [Field F] [AddCommGroup A]
    (χ : F →+ A) (hnontrivial : ∃ y : F, χ y ≠ 0) :
    Function.Injective (fun a : F => fun x : F => χ (a * x)) := by
  intro a b hab
  by_contra hne
  obtain ⟨y, hy⟩ := hnontrivial
  have hd : a - b ≠ 0 := sub_ne_zero.mpr hne
  have heq := congrFun hab (y / (a - b))
  have hmul : (a - b) * (y / (a - b)) = y := by
    field_simp
  have hz : χ ((a - b) * (y / (a - b))) = 0 := by
    rw [sub_mul, map_sub]
    exact sub_eq_zero.mpr heq
  exact hy (hmul ▸ hz)

/-- A nontrivial additive root character has at least half as many distinct
square-scaled conjugates as there are nonzero field elements. -/
theorem unitary_finite_field_character_orbit_half
    (F A : Type*) [Field F] [Fintype F] [DecidableEq F]
    [DecidableEq Fˣ] [AddCommGroup A] [DecidableEq (F → A)]
    (χ : F →+ A) (hnontrivial : ∃ y : F, χ y ≠ 0) :
    Fintype.card F - 1 ≤ 2 *
      ((Finset.univ : Finset Fˣ).image
        (fun t : Fˣ => fun x : F => χ ((t ^ (2 : ℕ)).1 * x))).card := by
  classical
  let scaled : Fˣ → (F → A) := fun t x => χ (t.1 * x)
  have hinj : Function.Injective scaled := by
    intro a b hab
    apply Units.ext
    exact unitary_nontrivial_add_character_scaling_injective χ hnontrivial hab
  have hcard : ((Finset.univ : Finset Fˣ).image
      (scaled ∘ fun t : Fˣ => t ^ (2 : ℕ))).card =
      (unitaryNonzeroSquares F).card := by
    rw [← Finset.image_image]
    exact Finset.card_image_of_injOn (fun a _ b _ hab => hinj hab)
  have hhalf := unitary_finite_field_square_image_half F
  change Fintype.card F - 1 ≤ 2 *
    ((Finset.univ : Finset Fˣ).image
      (scaled ∘ fun t : Fˣ => t ^ (2 : ℕ))).card
  rw [hcard]
  exact hhalf

end Manin

/-! Provisional A207, §29 (v1 lines 6793–6803).

The finite split torus orbit and the character weight decomposition of an
irreducible representation are explicit inputs. This module isolates the
dimension consequence of distinct root characters. The actual root-group
generation, root detection, and finite-group representation construction
remain geometric/representation-theoretic inputs. -/

namespace Manin

/-- Distinct root weights with independent nonzero weight vectors consume
one dimension each. -/
theorem unitary_root_weights_card_le_dimension
    {C V : Type*} [Field C] [AddCommGroup V] [Module C V]
    [Module.Finite C V] {Weight : Type*} [DecidableEq Weight]
    (weights : Finset Weight) (vector : Weight → V)
    (hindependent : LinearIndependent C (fun w : weights => vector w.1)) :
    weights.card ≤ Module.finrank C V := by
  simpa using hindependent.fintype_card_le_finrank

/-- The source's `(q-1)/2` bound from an orbit of distinct torus-conjugate
root characters. `horbit` is the finite split-root calculation: the square
scaling action produces at least half of the nonzero field parameters.
`hindependent` is the standard distinct-character weight-space statement
for the restricted complex representation. -/
theorem unitary_root_orbit_dimension_bound
    {C V Torus Weight : Type*} [Field C] [AddCommGroup V] [Module C V]
    [Module.Finite C V] [DecidableEq Weight]
    (q : ℕ) (torus : Finset Torus) (character : Torus → Weight)
    (vector : Weight → V)
    (horbit : q - 1 ≤ 2 * (torus.image character).card)
    (hindependent : LinearIndependent C
      (fun w : torus.image character => vector w.1)) :
    q - 1 ≤ 2 * Module.finrank C V := by
  have hdim := unitary_root_weights_card_le_dimension
    (torus.image character) vector hindependent
  omega

/-- The torus orbit count factors through square scaling. Once the
nontrivial root character separates distinct square parameters, counting
square parameters counts distinct conjugate characters. -/
theorem unitary_square_scaling_orbit_card
    {Torus Scale Weight : Type*} [DecidableEq Scale] [DecidableEq Weight]
    (torus : Finset Torus) (square : Torus → Scale)
    (scaledCharacter : Scale → Weight)
    (hseparate : Set.InjOn scaledCharacter (torus.image square)) :
    (torus.image (scaledCharacter ∘ square)).card =
      (torus.image square).card := by
  rw [← Finset.image_image]
  exact Finset.card_image_of_injOn hseparate

/-- Apply the orbit count to an irreducible representation nontrivial on the
normal subgroup. The actual root-detection argument and torus conjugation
law are deliberately separate inputs. -/
theorem unitary_irrep_dimension_of_root_detection
    {C V Root Torus Weight : Type*} [Field C] [AddCommGroup V]
    [Module C V] [Module.Finite C V] [DecidableEq Weight]
    (q : ℕ) (torus : Root → Finset Torus)
    (character : Root → Torus → Weight) (vector : Weight → V)
    (Irreducible NontrivialOnNormal : Prop)
    (hirreducible : Irreducible) (hnontrivial : NontrivialOnNormal)
    (hrootDetection : Irreducible → NontrivialOnNormal → ∃ α : Root,
      q - 1 ≤ 2 * ((torus α).image (character α)).card)
    (hweightIndependence : ∀ α : Root,
      LinearIndependent C
        (fun w : (torus α).image (character α) => vector w.1)) :
    q - 1 ≤ 2 * Module.finrank C V := by
  obtain ⟨α, horbit⟩ := hrootDetection hirreducible hnontrivial
  exact unitary_root_orbit_dimension_bound q (torus α) (character α)
    vector horbit (hweightIndependence α)

/-- The finite-field form needed for a detected root group. The only
representation-theoretic premise left is independence of nonzero vectors in
the distinct root-character weight spaces. -/
theorem unitary_finite_field_root_dimension
    {F A C V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [DecidableEq Fˣ] [AddCommGroup A] [DecidableEq (F → A)]
    [Field C] [AddCommGroup V] [Module C V] [Module.Finite C V]
    (χ : F →+ A) (hnontrivial : ∃ y : F, χ y ≠ 0)
    (vector : (F → A) → V)
    (hindependent : LinearIndependent C
      (fun w : ((Finset.univ : Finset Fˣ).image
        (fun t : Fˣ => fun x : F => χ ((t ^ (2 : ℕ)).1 * x))) =>
        vector w.1)) :
    Fintype.card F - 1 ≤ 2 * Module.finrank C V := by
  exact unitary_root_orbit_dimension_bound (Fintype.card F)
    (Finset.univ : Finset Fˣ)
    (fun t : Fˣ => fun x : F => χ ((t ^ (2 : ℕ)).1 * x))
    vector (unitary_finite_field_character_orbit_half F A χ hnontrivial)
    hindependent

end Manin
