import HilbertWWSpectral
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! §24. Derive the basis action from range containment and the
adjoint eigenrelations. Evaluation includes the Fourier twist. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Finset
open scoped ComplexConjugate InnerProductSpace
variable {ι J H U : Type} [DecidableEq ι] [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem basis_action (l : Finset ι) (v : ι → H) (T : H →ₗ[ℂ] H) (A lam : ι → ℝ)
    (orth : ∀ i ∈ l, ∀ j ∈ l, ⟪v i,v j⟫_ℂ = if i = j then 1 else 0)
    (ran : ∀ y, T y ∈ Submodule.span ℂ (v '' (l : Set ι)))
    (eig : ∀ i ∈ l, ∀ y, ⟪v i,T y⟫_ℂ = (↑(A i * lam i):ℂ) * ⟪v i,y⟫_ℂ)
    (e : OrthonormalBasis J ℂ H) (ev : U → H →ₗ[ℂ] ℂ) (j : J) (x : U) :
    ev x (T (e j)) = ∑ i ∈ l, (↑(A i * lam i):ℂ) * ev x (v i) * conj (e.repr (v i) j) := by
  classical
  have aux : ∀ z ∈ Submodule.span ℂ (v '' (l : Set ι)),
      (∑ i ∈ l, ⟪v i,z⟫_ℂ • v i) = z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k,hk,rfl⟩ := hz
      rw [sum_eq_single_of_mem k hk]
      · rw [orth k hk k hk,if_pos rfl,one_smul]
      intro i hi h
      rw [orth i hi k hk,if_neg h,zero_smul]
    | zero => simp
    | add a b _ _ ha hb => simp only [inner_add_right,add_smul,sum_add_distrib,ha,hb]
    | smul c a _ ha =>
      simp only [inner_smul_right,mul_smul,← Finset.smul_sum,ha]
  have he := congrArg (ev x) (aux _ (ran (e j)))
  rw [map_sum] at he
  refine he.symm.trans (sum_congr rfl ?_)
  intro i hi
  rw [map_smul,smul_eq_mul,eig i hi,e.repr_apply_apply,inner_conj_symm]
  ring

theorem basis_line (v : H) (e : OrthonormalBasis J ℂ H) (ev : U → H →ₗ[ℂ] ℂ) (x : U) :
    ev x v = ∑ j, e.repr v j * ev x (e j) := by
  simpa only [map_sum,map_smul,smul_eq_mul] using (congrArg (ev x) (e.sum_repr v)).symm

end QuadraticTwists.Hilbert.Hecke
