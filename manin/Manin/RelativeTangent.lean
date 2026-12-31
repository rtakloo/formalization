import Mathlib.Algebra.Algebra.Pi
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Smooth.Kaehler

/-! Lemma 9.1, Step 3. A smooth affine coordinate ring represented by
functions on its points has enough point derivations to detect any nonzero
Kähler differential. The characteristic-zero kernel assertion is a separate
field-theoretic input, needed only at the generic point. -/

namespace Manin

universe u

variable {K Z : Type u} [Field K]

/-- Pass the generic kernel assertion through the map on differentials. -/
theorem relative_differential_kernel {A F : Type u} [CommRing A] [Field F]
    [Algebra K A] [Algebra K F] [Algebra A F] [IsScalarTower K A F]
    (hi : Function.Injective (algebraMap A F))
    (hker : ∀ x : F, KaehlerDifferential.D K F x = 0 → IsAlgebraic K x)
    (f : A) (hf : KaehlerDifferential.D K A f = 0) : IsAlgebraic K f := by
  apply (isAlgebraic_algebraMap_iff (R := K) hi).mp
  apply hker
  rw [← KaehlerDifferential.map_D K K A F, hf, map_zero]

/-- Projectivity of the module of differentials on a smooth affine scheme
allows a nonzero differential to be tested by a global vector field. -/
theorem relative_derivation_of_differential {A : Type u} [CommRing A] [Algebra K A]
    [Algebra.FormallySmooth K A] {f : A} (hf : KaehlerDifferential.D K A f ≠ 0) :
    ∃ δ : Derivation K A A, δ f ≠ 0 := by
  obtain ⟨l, hl⟩ := not_forall.mp
    (mt (Module.forall_dual_apply_eq_zero_iff A (KaehlerDifferential.D K A f)).mp hf)
  exact ⟨l.compDer (KaehlerDifferential.D K A), hl⟩

variable (A : Subalgebra K (Z → K))

/-- Evaluate a regular vector field at z, using the underlying submodule
of functions as the domain of the test in the character argument. -/
noncomputable def relativeTangentAt (z : Z) (δ : Derivation K A A) :
    A.toSubmodule →ₗ[K] K :=
  ((LinearMap.proj z : (Z → K) →ₗ[K] K).comp A.val.toLinearMap).comp
    (δ.toLinearMap.comp A.toSubmoduleEquiv.toLinearMap)

noncomputable def relativeTangents : Set (A.toSubmodule →ₗ[K] K) :=
  {D | ∃ (z : Z) (δ : Derivation K A A), D = relativeTangentAt A z δ}

theorem relative_tangent_leibniz {D : A.toSubmodule →ₗ[K] K} (hD : D ∈ relativeTangents A) :
    ∃ z : Z, ∀ f g : A,
      D (A.toSubmoduleEquiv.symm (f * g)) =
        f.val z * D (A.toSubmoduleEquiv.symm g) +
        g.val z * D (A.toSubmoduleEquiv.symm f) := by
  obtain ⟨z, δ, rfl⟩ := hD
  refine ⟨z, fun f g => ?_⟩
  change (δ (f * g)).val z = f.val z * (δ g).val z + g.val z * (δ f).val z
  exact congrArg (fun v : A => v.val z) (δ.leibniz f g)

theorem relative_tangent_one (D : A.toSubmodule →ₗ[K] K) (hD : D ∈ relativeTangents A) :
    D ⟨1, A.one_mem⟩ = 0 := by
  obtain ⟨z, δ, rfl⟩ := hD
  change (δ (1 : A)).val z = 0
  exact congrArg (fun v : A => v.val z) δ.map_one_eq_zero

theorem relative_tangent_detect [Algebra.FormallySmooth K A] (f : A.toSubmodule)
    (hf : KaehlerDifferential.D K A (A.toSubmoduleEquiv f) ≠ 0) :
    ∃ D ∈ relativeTangents A, D f ≠ 0 := by
  obtain ⟨δ, hδ⟩ := relative_derivation_of_differential hf
  have hp : ∃ z : Z, (δ (A.toSubmoduleEquiv f)).val z ≠ 0 := by
    apply not_forall.mp
    intro hz
    exact hδ (Subtype.ext (funext hz))
  obtain ⟨z, hz⟩ := hp
  exact ⟨relativeTangentAt A z δ, ⟨z, δ, rfl⟩, hz⟩

/-- This is the separation premise for relative_select with M = A.toSubmodule. -/
theorem relative_tangent_separation [IsAlgClosed K] [IsDomain A] [Algebra.FormallySmooth K A]
    (hker : ∀ x : A, KaehlerDifferential.D K A x = 0 → IsAlgebraic K x)
    (f : A.toSubmodule) (hf : ¬ ∃ b : K, ∀ z, f.val z = b) :
    ∃ D ∈ relativeTangents A, D f ≠ 0 := by
  apply relative_tangent_detect A f
  intro he
  have halg := hker _ he
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible K
    (minpoly.irreducible halg.isIntegral)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one K (A.toSubmoduleEquiv f) hdeg
  apply hf
  refine ⟨c, fun z => ?_⟩
  exact congrArg (fun x : A => x.val z) hc.symm

end Manin
