import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.RingTheory.Noetherian.Defs

/-! Provisional A214. A joint orthonormal eigenbasis for commuting
self-adjoint Gram and projector operators, with vanishing coefficients
for vectors in the projector kernel. Identifying the concrete finite-group
operators with this abstract pair remains a separate application step. -/

namespace Manin

/-- A vector killed by a self-adjoint projector has zero coefficient on
every basis eigenvector with a nonzero projector eigenvalue. -/
theorem unitary_kernel_coeff_zero_of_projector_eigenbasis
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι]
    (P : E →ₗ[ℝ] E) (hP : P.IsSymmetric)
    (b : OrthonormalBasis ι ℝ E) (eigP : ι → ℝ)
    (heigP : ∀ i, P (b i) = eigP i • b i)
    (v : E) (hv : P v = 0) (i : ι)
    (hi : P (b i) ≠ 0) : b.repr v i = 0 := by
  have hμ : eigP i ≠ 0 := by
    intro h
    apply hi
    simp [heigP, h]
  rw [b.repr_apply_apply]
  have hinner : inner (b i) (P v) = inner (P (b i)) v := (hP (b i) v).symm
  simp only [hv, inner_zero_right, heigP i, real_inner_smul_left] at hinner
  exact (mul_eq_zero.mp hinner.symm).resolve_left hμ

set_option maxHeartbeats 0

/-- A commuting self-adjoint pair admits a joint orthonormal eigenbasis.
The infinite eigenvalue-pair index is restricted to its finite nonzero
support before Mathlib's subordinate-basis constructor is applied. -/
theorem unitary_joint_orthonormal_eigenbasis
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (N : ℕ)
    (hN : Module.finrank ℝ E = N)
    (T P : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (hP : P.IsSymmetric)
    (hcomm : Commute T P) :
    ∃ (b : OrthonormalBasis (Fin N) ℝ E)
      (eigT eigP : Fin N → ℝ),
      (∀ i, T (b i) = eigT i • b i) ∧
      (∀ i, P (b i) = eigP i • b i) := by
  let joint : ℝ × ℝ → Submodule ℝ E := fun α =>
    (Module.End.eigenspace T α.2) ⊓ (Module.End.eigenspace P α.1)
  let hsum : DirectSum.IsInternal joint :=
    LinearMap.IsSymmetric.directSum_isInternal_of_commute hT hP hcomm
  let horth := LinearMap.IsSymmetric.orthogonalFamily_eigenspace_inf_eigenspace hT hP
  have hfinite : Finite {α : ℝ × ℝ // joint α ≠ ⊥} :=
    (WellFoundedGT.finite_ne_bot_of_iSupIndep
      hsum.submodule_iSupIndep).to_subtype
  letI : Fintype {α : ℝ × ℝ // joint α ≠ ⊥} := Fintype.ofFinite _
  let hsum' : DirectSum.IsInternal (fun α : {α // joint α ≠ ⊥} => joint α.1) :=
    DirectSum.isInternal_ne_bot_iff.mpr hsum
  let horth' := horth.comp (f := (fun α : {α // joint α ≠ ⊥} => α.1))
    Subtype.coe_injective
  let b := hsum'.subordinateOrthonormalBasis hN horth'
  let α : Fin N → {α : ℝ × ℝ // joint α ≠ ⊥} := fun i =>
    hsum'.subordinateOrthonormalBasisIndex hN i horth'
  refine ⟨b, (fun i => (α i).1.2), (fun i => (α i).1.1), ?_, ?_⟩
  · intro i
    have hmem := hsum'.subordinateOrthonormalBasis_subordinate hN i horth'
    exact Module.End.mem_eigenspace_iff.mp (Submodule.mem_inf.mp hmem).1
  · intro i
    have hmem := hsum'.subordinateOrthonormalBasis_subordinate hN i horth'
    exact Module.End.mem_eigenspace_iff.mp (Submodule.mem_inf.mp hmem).2

/-- The common orthonormal basis is adapted to the projector kernel:
kernel vectors have zero coordinates on all basis elements outside it. -/
theorem unitary_gram_basis_adapted_to_kernel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (N : ℕ)
    (hN : Module.finrank ℝ E = N)
    (T P : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (hP : P.IsSymmetric)
    (hcomm : Commute T P) :
    ∃ (b : OrthonormalBasis (Fin N) ℝ E) (eigT : Fin N → ℝ),
      (∀ i, T (b i) = eigT i • b i) ∧
      (∀ v : E, P v = 0 → ∀ i, P (b i) ≠ 0 → b.repr v i = 0) := by
  obtain ⟨b, eigT, eigP, hTg, hPg⟩ :=
    unitary_joint_orthonormal_eigenbasis N hN T P hT hP hcomm
  refine ⟨b, eigT, hTg, ?_⟩
  intro v hv i hi
  exact unitary_kernel_coeff_zero_of_projector_eigenbasis P hP b eigP hPg v hv i hi

end Manin
