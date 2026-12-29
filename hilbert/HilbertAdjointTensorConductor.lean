import Mathlib.RepresentationTheory.Invariants
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith

/-! Manuscript v1.tex §29, lines 6880–6895. The inertia contribution
together with monodromy is the codimension of the inertia-fixed kernel.
The proof works for arbitrary endomorphisms, in particular the nilpotent
operators of Weil–Deligne parameters. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Module TensorProduct Finset
open scoped TensorProduct
variable {G V W : Type} [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def adjointFixedKernel (ρ : Representation ℂ G V) (N : V →ₗ[ℂ] V) (H : Subgroup G) :=
  Representation.invariants (ρ.comp H.subtype) ⊓ LinearMap.ker N

def adjointTensorN (N : V →ₗ[ℂ] V) (M : W →ₗ[ℂ] W) :
    V ⊗[ℂ] W →ₗ[ℂ] V ⊗[ℂ] W :=
  TensorProduct.map N LinearMap.id + TensorProduct.map LinearMap.id M

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  (ρ : Representation ℂ G V) (τ : Representation ℂ G W)
  (N : V →ₗ[ℂ] V) (M : W →ₗ[ℂ] W) (H : Subgroup G)

theorem adjoint_tensor_fixed_rank :
    finrank ℂ (adjointFixedKernel ρ N H) * finrank ℂ (adjointFixedKernel τ M H) ≤
    finrank ℂ (adjointFixedKernel (ρ.tprod τ) (adjointTensorN N M) H) := by
  let A := adjointFixedKernel ρ N H
  let B := adjointFixedKernel τ M H
  let C := adjointFixedKernel (ρ.tprod τ) (adjointTensorN N M) H
  let f := TensorProduct.map A.subtype B.subtype
  have inj : Function.Injective f :=
    TensorProduct.map_injective_of_flat_flat _ _ A.subtype_injective B.subtype_injective
  have into (z : A ⊗[ℂ] B) : f z ∈ C := by
    induction z with
    | zero => rw [map_zero]; exact C.zero_mem
    | add x y hx hy => rw [map_add]; exact C.add_mem hx hy
    | tmul x y =>
      change x.val ⊗ₜ[ℂ] y.val ∈ C
      constructor
      · intro g
        change TensorProduct.map (ρ g.val) (τ g.val) (x.val ⊗ₜ[ℂ] y.val) = _
        have hx : ρ g.val x.val = x.val := x.property.1 g
        have hy : τ g.val y.val = y.val := y.property.1 g
        rw [TensorProduct.map_tmul,hx,hy]
      · have hx : N x.val = 0 := x.property.2
        have hy : M y.val = 0 := y.property.2
        change adjointTensorN N M (x.val ⊗ₜ[ℂ] y.val) = 0
        simp [adjointTensorN,TensorProduct.map_tmul,hx,hy]
  have h : Function.Injective (f.codRestrict C into) :=
    fun _ _ e => inj (congrArg Subtype.val e)
  have v := LinearMap.finrank_le_finrank_of_injective h
  rw [Module.finrank_tensorProduct] at v
  exact v

def adjointFixedCodim (ρ : Representation ℂ G V) (N : V →ₗ[ℂ] V) (H : Subgroup G) : ℝ :=
  (finrank ℂ V:ℝ) - finrank ℂ (adjointFixedKernel ρ N H)

theorem adjoint_tensor_fixed_codim :
    adjointFixedCodim (ρ.tprod τ) (adjointTensorN N M) H ≤
      (finrank ℂ W:ℝ) * adjointFixedCodim ρ N H +
      (finrank ℂ V:ℝ) * adjointFixedCodim τ M H := by
  have a : (finrank ℂ (adjointFixedKernel ρ N H):ℝ) ≤ finrank ℂ V :=
    Nat.cast_le.mpr (adjointFixedKernel ρ N H).finrank_le
  have b : (finrank ℂ (adjointFixedKernel τ M H):ℝ) ≤ finrank ℂ W :=
    Nat.cast_le.mpr (adjointFixedKernel τ M H).finrank_le
  have c := Nat.cast_le (α:=ℝ) |>.mpr (adjoint_tensor_fixed_rank ρ τ N M H)
  rw [Nat.cast_mul] at c
  unfold adjointFixedCodim
  rw [Module.finrank_tensorProduct,Nat.cast_mul]
  linarith only [c,mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

/-- Lower numbering on a finite inertia quotient. Level zero is inertia
and the subsequent r levels give the wild part. -/
def adjointWDConductor (ρ : Representation ℂ G V) (N : V →ₗ[ℂ] V)
    (J : ℕ → Subgroup G) (r : ℕ) : ℝ :=
  adjointFixedCodim ρ N (J 0) +
  ∑ i ∈ range r, ((Nat.card (J (i+1)):ℝ) / Nat.card (J 0)) *
    adjointFixedCodim ρ 0 (J (i+1))

omit [FiniteDimensional ℂ V] in
theorem adjoint_wd_decomposition (J : ℕ → Subgroup G) (r : ℕ) :
    adjointWDConductor ρ N J r = adjointWDConductor ρ 0 J r +
      ((finrank ℂ (Representation.invariants (ρ.comp (J 0).subtype)):ℝ) -
        finrank ℂ (adjointFixedKernel ρ N (J 0))) := by
  have h : adjointFixedKernel ρ 0 (J 0) = Representation.invariants (ρ.comp (J 0).subtype) := by
    simp [adjointFixedKernel]
  unfold adjointWDConductor
  rw [adjointFixedCodim,adjointFixedCodim,h]
  ring

/-- The inequality holds level by level, so any common finite
filtration works. No restrictions on the jumps are needed. -/
theorem adjoint_tensor_conductor (J : ℕ → Subgroup G) (r : ℕ) :
    adjointWDConductor (ρ.tprod τ) (adjointTensorN N M) J r ≤
      (finrank ℂ W:ℝ) * adjointWDConductor ρ N J r +
      (finrank ℂ V:ℝ) * adjointWDConductor τ M J r := by
  have hz : adjointTensorN (0 : V →ₗ[ℂ] V) (0 : W →ₗ[ℂ] W) = 0 := by
    ext x y
    simp [adjointTensorN,TensorProduct.map_tmul]
  unfold adjointWDConductor
  rw [mul_add,mul_add,add_add_add_comm, mul_sum,mul_sum,← sum_add_distrib]
  refine add_le_add (adjoint_tensor_fixed_codim ρ τ N M (J 0)) (sum_le_sum ?_)
  intro i _
  have h := adjoint_tensor_fixed_codim ρ τ 0 0 (J (i+1))
  rw [hz] at h
  rw [mul_left_comm (finrank ℂ W:ℝ),mul_left_comm (finrank ℂ V:ℝ),← mul_add]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- In dimension two this gives a uniform finite-place bound from
bounds for the parameters and their duals. -/
theorem adjoint_tensor_two (J : ℕ → Subgroup G) (r : ℕ)
    (hv : finrank ℂ V = 2) (hw : finrank ℂ W = 2) (B : ℝ)
    (h : adjointWDConductor ρ N J r ≤ B) (h' : adjointWDConductor τ M J r ≤ B) :
    adjointWDConductor (ρ.tprod τ) (adjointTensorN N M) J r ≤ 4 * B := by
  refine (adjoint_tensor_conductor ρ τ N M J r).trans ?_
  rw [hv,hw,Nat.cast_ofNat]
  linarith

theorem adjoint_monodromy_bound (J : ℕ → Subgroup G) (r : ℕ) :
    adjointWDConductor ρ 0 J r ≤ adjointWDConductor ρ N J r ∧
    adjointWDConductor ρ N J r ≤ adjointWDConductor ρ 0 J r + finrank ℂ V := by
  let A := Representation.invariants (ρ.comp (J 0).subtype)
  have h : adjointFixedKernel ρ N (J 0) ≤ A := inf_le_left
  rw [adjoint_wd_decomposition ρ N]
  exact ⟨le_add_of_nonneg_right (sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_mono h))),
    add_le_add le_rfl ((sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr A.finrank_le))⟩

end QuadraticTwists.Hilbert.Hecke
