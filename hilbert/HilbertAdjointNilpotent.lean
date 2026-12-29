import HilbertAdjointInvariantSplit
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! §29, lines 6736–6739. The nonzero monodromy case for the local
adjoint roots. The multiplier below is for forward conjugation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
set_option maxHeartbeats 1600000

theorem adjoint_nilpotent_line (N X : M) (hn : IsNilpotent N) (nz : N ≠ 0)
    (ht : Matrix.trace X = 0) (hc : N * X = X * N) :
    ∃ a : ℂ, X = a • N := by
  have tn : Matrix.trace N = 0 := (Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero
  rw [Matrix.trace_fin_two] at ht tn
  have dn : N 1 1 = -N 0 0 := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans tn)
  have dx : X 1 1 = -X 0 0 := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans ht)
  have e (i j : Fin 2) := congrArg (fun A : M => A i j) hc
  have h := e 0 0
  have k := e 0 1
  have l := e 1 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, dn, dx] at h k l
  have ab : N 0 0 * X 0 1 = X 0 0 * N 0 1 := by linear_combination k / 2
  have ac : N 0 0 * X 1 0 = X 0 0 * N 1 0 := by linear_combination -l / 2
  have bc : N 0 1 * X 1 0 = X 0 1 * N 1 0 := by linear_combination h
  obtain ⟨i,j,ne⟩ : ∃ i j, N i j ≠ 0 := by
    by_contra! zero
    exact nz (Matrix.ext zero)
  refine ⟨X i j / N i j, ?_⟩
  ext u v
  rw [Matrix.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff ne]
  fin_cases i <;> fin_cases j <;> fin_cases u <;> fin_cases v <;>
    simp only [Fin.zero_eta, Fin.mk_one, dn, dx, mul_neg, neg_mul, neg_neg] <;>
    first | ring1 | linear_combination ab | linear_combination -ab |
      linear_combination ac | linear_combination -ac |
      linear_combination bc | linear_combination -bc

theorem adjoint_nilpotent_eigen (N : M) (hn : IsNilpotent N) (nz : N ≠ 0)
    (V : Submodule ℂ M) (hv : ∀ x ∈ V, N * x = x * N ∧ Matrix.trace x = 0)
    (g : Mˣ) (B : Module.End ℂ V)
    (hb : ∀ x, (B x : M) = (g : M) * (x : M) * (↑g⁻¹ : M))
    {c : ℂ} (forward : (g : M) * N * (↑g⁻¹ : M) = c • N)
    {b : ℂ} (eig : B.HasEigenvalue b) : b = c := by
  obtain ⟨x,hx⟩ := eig.exists_hasEigenvector
  have ne : (x : M) ≠ 0 := fun e => hx.2 (Subtype.ext e)
  obtain ⟨comm,tr⟩ := hv x x.property
  obtain ⟨a,ha⟩ := adjoint_nilpotent_line N x hn nz tr comm
  apply smul_left_injective ℂ ne
  change b • (x : M) = c • (x : M)
  calc b • (x : M) = (B x : M) := congrArg Subtype.val hx.apply_eq_smul.symm
       _ = c • (x : M) := by
         rw [hb, ha, mul_smul_comm, smul_mul_assoc, forward, smul_comm]

/-- With the inverse conjugation convention of the stability law,
a positive residue cardinality acts by its reciprocal on the line. -/
theorem adjoint_nilpotent_bound (N : M) (hn : IsNilpotent N) (nz : N ≠ 0)
    (V : Submodule ℂ M) (hv : ∀ x ∈ V, N * x = x * N ∧ Matrix.trace x = 0)
    (g : Mˣ) (B : Module.End ℂ V)
    (hb : ∀ x, (B x : M) = (g : M) * (x : M) * (↑g⁻¹ : M))
    {q : ℝ} (hq : 1 < q) (back : (↑g⁻¹ : M) * N * (g : M) = (q : ℂ) • N)
    {b : ℂ} (eig : B.HasEigenvalue b) : ‖b‖ = q⁻¹ ∧ ‖b‖ < 1 := by
  have pos : 0 < q := zero_lt_one.trans hq
  have eq := congrArg (fun X : M => (g : M) * X * (↑g⁻¹ : M)) back
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, Units.mul_inv,
    Units.mul_inv_cancel_left, mul_one] at eq
  rw [← mul_assoc] at eq
  have forward : (g : M) * N * (↑g⁻¹ : M) = (q : ℂ)⁻¹ • N := by
    exact (inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr pos.ne')
      ((g : M) * N * (↑g⁻¹ : M))).symm.trans (congrArg ((q : ℂ)⁻¹ • ·) eq.symm)
  rw [adjoint_nilpotent_eigen N hn nz V hv g B hb forward eig, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos]
  exact ⟨rfl, inv_lt_one_of_one_lt₀ hq⟩

end QuadraticTwists.Hilbert.Hecke
