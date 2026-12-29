import HilbertAdjointInvariantSplit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic

/-! §29, 6920–6958. Pad the trace-free Frobenius operator by a zero
block and extract a single triple for all local arguments. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Module
open scoped Classical
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
set_option maxHeartbeats 1800000

theorem adjoint_det_cubic {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (D : Module.End ℂ W) (h : finrank ℂ W = 3) :
    ∃ b : Fin 3 → ℂ, ∀ x : ℂ, LinearMap.det (LinearMap.id - x • D) =
      ∏ i : Fin 3, (1 - b i * x) := by
  let e := Module.finBasis ℂ W
  let A := LinearMap.toMatrix e e D
  have split := IsAlgClosed.splits A.charpoly
  have card := Polynomial.natDegree_eq_card_roots split
  rw [Polynomial.map_id, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at card
  obtain ⟨a,b,c,hr⟩ := Multiset.card_eq_three.mp (card.symm.trans h)
  refine ⟨![a,b,c], fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have eval := Polynomial.eval_eq_prod_roots_sub_of_monic_of_splits_id
    A.charpoly_monic split x⁻¹
  rw [hr, Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det] at eval
  have em : (Polynomial.evalRingHom x⁻¹).mapMatrix A.charmatrix =
      LinearMap.toMatrix e e (x⁻¹ • LinearMap.id - D) := by
    rw [map_sub, map_smul, LinearMap.toMatrix_id]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [A]
    simp [A, Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.one_apply, hij]
  rw [em, LinearMap.det_toMatrix] at eval
  have fac : (LinearMap.id - x • D) = x • (x⁻¹ • LinearMap.id - D) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hx, one_smul]
  rw [fac, LinearMap.det_smul, h, eval, Fin.prod_univ_three]
  simp
  field_simp
  ring

theorem adjoint_det_pad {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (D : Module.End ℂ W) (h : finrank ℂ W ≤ 3) :
    ∃ b : Fin 3 → ℂ, ∀ x : ℂ, LinearMap.det (LinearMap.id - x • D) =
      ∏ i : Fin 3, (1 - b i * x) := by
  let Z := Fin (3 - finrank ℂ W) → ℂ
  have hd : finrank ℂ (W × Z) = 3 := by
    simp only [Z, finrank_prod, finrank_pi, Fintype.card_fin]
    omega
  obtain ⟨b,hb⟩ := adjoint_det_cubic (D.prodMap (0 : Module.End ℂ Z)) hd
  refine ⟨b,fun x => ?_⟩
  have eq : LinearMap.id - x • D.prodMap (0 : Module.End ℂ Z) =
      (LinearMap.id - x • D).prodMap (LinearMap.id : Module.End ℂ Z) := by
    ext y <;> simp
  rw [← hb x, eq, LinearMap.det_prodMap, LinearMap.det_id, mul_one]

theorem adjoint_invariant_roots {F : Type} [Field F] [NumberField F]
    (w : FinitePlace F) {I : Type} (ρ : I → M) (N : M)
    (U V : Submodule ℂ M)
    (hu : ∀ x, x ∈ U ↔ (∀ i, ρ i * x = x * ρ i) ∧ N * x = x * N)
    (hv : ∀ x, x ∈ V ↔ x ∈ U ∧ Matrix.trace x = 0)
    (g : Mˣ) (A : Module.End ℂ U) (B : Module.End ℂ V)
    (ha : ∀ x, (A x : M) = (g : M) * (x : M) * (↑g⁻¹ : M))
    (hb : ∀ x, (B x : M) = (g : M) * (x : M) * (↑g⁻¹ : M)) :
    ∃ b : Fin 3 → ℂ,
      (∀ x : ℂ, LinearMap.det (LinearMap.id - x • B) =
        ∏ i : Fin 3, (1 - b i * x)) ∧
      ∀ β : FinitePlace F × Fin 3 → ℂ, (∀ i, β (w,i) = b i) → ∀ s : ℂ,
        (LinearMap.det (LinearMap.id - adjointPrimePower w s • A))⁻¹ =
          (1-adjointPrimePower w s)⁻¹ * adjointTriple β w s := by
  obtain ⟨e,_⟩ := adjoint_invariant_split U V ((hu 1).mpr (by simp)) hv
  have dim := e.finrank_eq
  rw [finrank_prod, finrank_self] at dim
  have hU := U.finrank_le
  rw [finrank_matrix, finrank_self, Fintype.card_fin] at hU
  obtain ⟨b,roots⟩ := adjoint_det_pad B (by omega)
  refine ⟨b,roots,fun β hβ s => ?_⟩
  apply adjoint_invariant_bad w s β ρ N U V hu hv g A B ha hb
  simpa only [hβ] using roots (adjointPrimePower w s)

end QuadraticTwists.Hilbert.Hecke
