import Manin.UnitaryDyadicRootOrbitDimension
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FieldSimp

/-! Provisional A210. Distinct character eigenvectors for a finite root
group action. This module proves simultaneous independence for the full
character family and applies A207's square count to its dimension. -/

namespace Manin

/-- Two nonzero root-character eigenvectors are independent when their
characters disagree at some root-group element. The action is an actual
family of linear endomorphisms; no independence is assumed. -/
theorem unitary_two_root_weights_independent
    {U C V : Type*} [Field C] [AddCommGroup V] [Module C V]
    (ρ : U → Module.End C V) (χ₁ χ₂ : U → C) (v₁ v₂ : V)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (heigen₁ : ∀ u, ρ u v₁ = χ₁ u • v₁)
    (heigen₂ : ∀ u, ρ u v₂ = χ₂ u • v₂)
    (hdistinct : ∃ u, χ₁ u ≠ χ₂ u) :
    LinearIndependent C (fun b : Bool => if b then v₁ else v₂) := by
  obtain ⟨u, hu⟩ := hdistinct
  let μ : Bool → C := fun b => if b then χ₁ u else χ₂ u
  have hμ : Function.Injective μ := by
    intro a b hab
    cases a <;> cases b <;> simp_all [μ]
  apply (ρ u).eigenvectors_linearIndependent' μ hμ
  intro b
  cases b
  · exact ⟨Module.End.mem_eigenspace_iff.mpr (heigen₂ u), hv₂⟩
  · exact ⟨Module.End.mem_eigenspace_iff.mpr (heigen₁ u), hv₁⟩

/-- Joint eigenvectors of a family of linear operators with distinct
eigenvalue functions are linearly independent. No single operator is
required to distinguish every pair. -/
theorem unitary_joint_eigenvectors_linearIndependent
    {U I C V : Type*} [Field C] [AddCommGroup V] [Module C V]
    (ρ : U → Module.End C V) (χ : I → U → C) (v : I → V)
    (hχ : Function.Injective χ) (hv : ∀ i, v i ≠ 0)
    (heigen : ∀ i u, ρ u (v i) = χ i u • v i) :
    LinearIndependent C v := by
  classical
  apply linearIndependent_iff'.2
  have haux (s : Finset I) :
      ∀ g : I → C, (∑ i ∈ s, g i • v i) = 0 → ∀ i ∈ s, g i = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      intro g hsum i hi
      have hsum' : g a • v a + ∑ j ∈ s, g j • v j = 0 := by
        simpa [Finset.sum_insert ha] using hsum
      have htail (u : U) :
          (∑ j ∈ s, ((χ j u - χ a u) * g j) • v j) = 0 := by
        have hact :
            (χ a u * g a) • v a + ∑ j ∈ s, (χ j u * g j) • v j = 0 := by
          calc
            _ = ρ u (g a • v a + ∑ j ∈ s, g j • v j) := by
              simp only [map_add, map_smul, map_sum, heigen, smul_smul]
              congr 1
              · rw [mul_comm]
              · apply Finset.sum_congr rfl
                intro j hj
                rw [mul_comm]
            _ = 0 := by rw [hsum']; simp
        have hscaled :
            (χ a u * g a) • v a + χ a u • (∑ j ∈ s, g j • v j) = 0 := by
          simpa [smul_add, mul_smul, mul_comm] using
            congrArg (fun z : V => χ a u • z) hsum'
        have heq : (∑ j ∈ s, (χ j u * g j) • v j) =
            χ a u • (∑ j ∈ s, g j • v j) :=
          add_left_cancel (hact.trans hscaled.symm)
        -- Subtract the scalar multiple of the original relation.
        calc
          _ = (∑ j ∈ s, (χ j u * g j) • v j) -
              χ a u • (∑ j ∈ s, g j • v j) := by
                simp_rw [sub_mul, sub_smul, Finset.sum_sub_distrib,
                  mul_smul, Finset.smul_sum]
          _ = 0 := sub_eq_zero.mpr heq
      -- For each tail index choose an operator separating it from the head.
      have htailzero (j : I) (hj : j ∈ s) : g j = 0 := by
        have hfun : χ j ≠ χ a := by
          intro heq
          have hja := hχ heq
          exact ha (hja ▸ hj)
        have hsome : ∃ u : U, χ j u ≠ χ a u := by
          by_contra h
          push_neg at h
          exact hfun (funext h)
        obtain ⟨u, hu⟩ := hsome
        have hz := ih (fun k => (χ k u - χ a u) * g k) (htail u) j hj
        exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hu)
      rcases Finset.mem_insert.mp hi with rfl | hi
      · have hz : (∑ j ∈ s, g j • v j) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [htailzero j hj]
          simp
        rw [hz, add_zero] at hsum'
        exact (smul_eq_zero.mp hsum').resolve_right (hv i)
      · exact htailzero i hi
  intro s
  exact haux s

/-- A nontrivial multiplicative-valued character of the additive field
separates scalar parameters. This is the character type appropriate for
complex eigenvalues of an actual root-group representation. -/
theorem unitary_mul_character_scaling_injective
    {F C : Type*} [Field F] [CommMonoid C]
    (χ : F → C) (hadd : ∀ x y, χ (x + y) = χ x * χ y)
    (hzero : χ 0 = 1) (hnontrivial : ∃ y, χ y ≠ 1) :
    Function.Injective (fun a : F => fun x : F => χ (a * x)) := by
  intro a b hab
  by_contra hne
  obtain ⟨y, hy⟩ := hnontrivial
  have hd : a - b ≠ 0 := sub_ne_zero.mpr hne
  let z : F := y / (a - b)
  have hmul : (a - b) * z = y := by
    dsimp [z]
    field_simp
  have heq : χ (a * z) = χ (b * z) := congrFun hab z
  have hunit : χ (b * z) * χ (-(b * z)) = 1 := by
    rw [← hadd, add_neg_cancel, hzero]
  have hyone : χ y = 1 := by
    rw [← hmul, sub_mul, sub_eq_add_neg, hadd]
    rw [heq]
    exact hunit
  exact hy hyone

/-- The A207 nonzero-square count applies to multiplicative-valued
characters of the additive field, the type used for root-group eigenvalues. -/
theorem unitary_mul_character_square_orbit_half
    (F C : Type*) [Field F] [Fintype F] [DecidableEq F]
    [DecidableEq Fˣ] [CommMonoid C] [DecidableEq (F → C)]
    (χ : F → C) (hadd : ∀ x y, χ (x + y) = χ x * χ y)
    (hzero : χ 0 = 1) (hnontrivial : ∃ y, χ y ≠ 1) :
    Fintype.card F - 1 ≤ 2 *
      ((Finset.univ : Finset Fˣ).image
        (fun t : Fˣ => fun x : F => χ ((t ^ (2 : ℕ)).1 * x))).card := by
  classical
  let scaled : Fˣ → (F → C) := fun t x => χ (t.1 * x)
  have hinj : Function.Injective scaled := by
    intro a b hab
    apply Units.ext
    exact unitary_mul_character_scaling_injective χ hadd hzero hnontrivial hab
  have hcard : ((Finset.univ : Finset Fˣ).image
      (scaled ∘ fun t : Fˣ => t ^ (2 : ℕ))).card =
      (unitaryNonzeroSquares F).card := by
    rw [← Finset.image_image]
    exact Finset.card_image_of_injOn (fun a _ b _ hab => hinj hab)
  change Fintype.card F - 1 ≤ 2 *
    ((Finset.univ : Finset Fˣ).image
      (scaled ∘ fun t : Fˣ => t ^ (2 : ℕ))).card
  rw [hcard]
  exact unitary_finite_field_square_image_half F

/-- A finite-field root action with nonzero eigenvectors in the
square-scaled character spaces has representation dimension at least
`(q-1)/2`. The group action and its eigenvector law are actual inputs. -/
theorem unitary_mul_character_root_dimension
    {F C V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [DecidableEq Fˣ] [Field C] [DecidableEq (F → C)]
    [AddCommGroup V] [Module C V] [Module.Finite C V]
    (χ : F → C) (hadd : ∀ x y, χ (x + y) = χ x * χ y)
    (hzero : χ 0 = 1) (hnontrivial : ∃ y, χ y ≠ 1)
    (ρ : F → Module.End C V) (vector : (F → C) → V)
    (hv : ∀ w : ((Finset.univ : Finset Fˣ).image
      (fun t : Fˣ => fun x : F => χ ((t ^ (2 : ℕ)).1 * x))),
      vector w.1 ≠ 0)
    (heigen : ∀ w : ((Finset.univ : Finset Fˣ).image
      (fun t : Fˣ => fun x : F => χ ((t ^ (2 : ℕ)).1 * x))),
      ∀ u : F, ρ u (vector w.1) = w.1 u • vector w.1) :
    Fintype.card F - 1 ≤ 2 * Module.finrank C V := by
  let orbit : Finset (F → C) := (Finset.univ : Finset Fˣ).image
    (fun t : Fˣ => fun x : F => χ ((t ^ (2 : ℕ)).1 * x))
  have hli : LinearIndependent C (fun w : orbit => vector w.1) :=
    unitary_joint_eigenvectors_linearIndependent ρ
      (fun w : orbit => w.1) (fun w : orbit => vector w.1)
      Subtype.coe_injective hv heigen
  have hdim := hli.fintype_card_le_finrank
  have hcount := unitary_mul_character_square_orbit_half F C χ hadd hzero hnontrivial
  change Fintype.card F - 1 ≤ 2 * orbit.card at hcount
  simpa using Nat.le_trans hcount (Nat.mul_le_mul_left 2 (by simpa using hdim))

end Manin
