import HilbertAdjointRankinRoots
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Trace

/-! §29, lines 6736–6739. Split the endomorphisms commuting with
inertia and monodromy before taking the local Frobenius determinant. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
set_option maxHeartbeats 1200000

theorem adjoint_invariant_split (U V : Submodule ℂ M) (h : (1 : M) ∈ U)
    (hv : ∀ x, x ∈ V ↔ x ∈ U ∧ Matrix.trace x = 0) :
    ∃ e : (ℂ × V) ≃ₗ[ℂ] U, ∀ y, (e y : M) = y.1 • (1 : M) + (y.2 : M) := by
  let f : (ℂ × V) →ₗ[ℂ] U := {
    toFun := fun y => ⟨y.1 • (1 : M) + (y.2 : M),
      U.add_mem (U.smul_mem _ h) ((hv _).mp y.2.property).1⟩
    map_add' := by
      intro a b
      apply Subtype.ext
      change (a.1+b.1) • (1 : M) + ((a.2 : M)+(b.2 : M)) = _ + _
      rw [add_smul]
      exact add_add_add_comm _ _ _ _
    map_smul' := by
      intro c a
      apply Subtype.ext
      change (c * a.1) • (1 : M) + c • (a.2 : M) = c • (a.1 • (1 : M) + (a.2 : M))
      rw [smul_add, mul_smul] }
  have tr (c : ℂ) : Matrix.trace (c • (1 : M)) = c * 2 := by
    simp [Matrix.trace_smul]
  have inj : Function.Injective f := by
    intro a b he
    have e : a.1 • (1 : M) + (a.2 : M) = b.1 • (1 : M) + (b.2 : M) :=
      congrArg Subtype.val he
    have t := congrArg Matrix.trace e
    rw [Matrix.trace_add, Matrix.trace_add, tr, tr, ((hv _).mp a.2.property).2,
      ((hv _).mp b.2.property).2, add_zero, add_zero] at t
    have eq := mul_right_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) t
    rw [eq] at e
    exact Prod.ext eq (Subtype.ext (add_left_cancel e))
  have sur : Function.Surjective f := by
    intro z
    let c := Matrix.trace (z : M) / 2
    have hz : (z : M) - c • (1 : M) ∈ V := by
      refine (hv _).mpr ⟨U.sub_mem z.property (U.smul_mem _ h), ?_⟩
      rw [Matrix.trace_sub, tr]
      unfold c
      ring
    refine ⟨(c, ⟨_,hz⟩), Subtype.ext ?_⟩
    exact add_sub_cancel _ _
  exact ⟨LinearEquiv.ofBijective f ⟨inj,sur⟩, fun _ => rfl⟩

theorem adjoint_invariant_det (U V : Submodule ℂ M) (h : (1 : M) ∈ U)
    (hv : ∀ x, x ∈ V ↔ x ∈ U ∧ Matrix.trace x = 0)
    (g : Mˣ) (A : Module.End ℂ U) (B : Module.End ℂ V)
    (ha : ∀ x, (A x : M) = (g : M) * (x : M) * (↑g⁻¹ : M))
    (hb : ∀ x, (B x : M) = (g : M) * (x : M) * (↑g⁻¹ : M))
    (x : ℂ) :
    LinearMap.det (LinearMap.id - x • A) =
      (1-x) * LinearMap.det (LinearMap.id - x • B) := by
  obtain ⟨e,he⟩ := adjoint_invariant_split U V h hv
  let L := LinearMap.mulLeft ℂ (1-x)
  let D := L.prodMap (LinearMap.id - x • B)
  have eq : (LinearMap.id - x • A) = e.toLinearMap ∘ₗ D ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext
    intro z
    obtain ⟨y,rfl⟩ := e.surjective z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    apply Subtype.ext
    change (e y : M) - x • (A (e y) : M) = (e (D y) : M)
    rw [ha, he, he]
    change _ = ((1-x)*y.1) • (1 : M) + ((y.2 : M) - x • (B y.2 : M))
    rw [hb, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, Units.mul_inv,
      sub_mul, one_mul, sub_smul, mul_smul, smul_add]
    abel
  rw [eq, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_mulLeft]


theorem adjoint_invariant_bad {F : Type} [Field F] [NumberField F]
    (w : FinitePlace F) (s : ℂ) (β : FinitePlace F × Fin 3 → ℂ)
    {I : Type} (ρ : I → M) (N : M)
    (U V : Submodule ℂ M)
    (hu : ∀ x, x ∈ U ↔ (∀ i, ρ i * x = x * ρ i) ∧ N * x = x * N)
    (hv : ∀ x, x ∈ V ↔ x ∈ U ∧ Matrix.trace x = 0)
    (g : Mˣ) (A : Module.End ℂ U) (B : Module.End ℂ V)
    (ha : ∀ x, (A x : M) = (g : M) * (x : M) * (↑g⁻¹ : M))
    (hb : ∀ x, (B x : M) = (g : M) * (x : M) * (↑g⁻¹ : M))
    (roots : LinearMap.det (LinearMap.id - adjointPrimePower w s • B) =
      ∏ i : Fin 3, (1 - β (w,i) * adjointPrimePower w s)) :
    (LinearMap.det (LinearMap.id - adjointPrimePower w s • A))⁻¹ =
      (1-adjointPrimePower w s)⁻¹ * adjointTriple β w s := by
  have h : (1 : M) ∈ U := (hu 1).mpr (by simp)
  rw [adjoint_invariant_det U V h hv g A B ha hb, roots, mul_inv]
  rfl

end QuadraticTwists.Hilbert.Hecke
