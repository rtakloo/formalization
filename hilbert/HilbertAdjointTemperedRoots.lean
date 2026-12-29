import HilbertAdjointFrobenius
import HilbertAdjointInvariantRoots
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! §29, lines 6920–6928. Temperedness of reciprocal determinant
roots from the spectrum on the trace-free invariant space. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Module
open scoped Classical
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
set_option maxHeartbeats 1600000

theorem adjoint_root_eigen {W : Type} [AddCommGroup W] [Module ℂ W]
    (B : Module.End ℂ W) {b : Fin 3 → ℂ}
    (roots : ∀ x : ℂ, LinearMap.det (LinearMap.id - x • B) =
      ∏ i : Fin 3, (1 - b i * x)) (i : Fin 3) (hi : b i ≠ 0) :
    B.HasEigenvalue (b i) := by
  have hd : LinearMap.det (LinearMap.id - (b i)⁻¹ • B) = 0 := by
    rw [roots]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [mul_inv_cancel₀ hi, sub_self])
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.bot_lt_ker_of_det_eq_zero hd).ne'
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smul_apply, sub_eq_zero] at hv
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_,hn⟩
  have h := congrArg (fun w : W => b i • w) hv
  simpa only [smul_smul, mul_inv_cancel₀ hi, one_smul] using h.symm

theorem adjoint_root_bound {W : Type} [AddCommGroup W] [Module ℂ W]
    (B : Module.End ℂ W) {b : Fin 3 → ℂ}
    (roots : ∀ x : ℂ, LinearMap.det (LinearMap.id - x • B) =
      ∏ i : Fin 3, (1 - b i * x))
    (bound : ∀ z : ℂ, B.HasEigenvalue z → ‖z‖ ≤ 1) (i : Fin 3) : ‖b i‖ ≤ 1 := by
  by_cases h : b i = 0
  · simp [h]
  exact bound _ (adjoint_root_eigen _ roots i h)

theorem adjoint_diagonal_eigen {V : Submodule ℂ M} (g S : Mˣ)
    (d : Fin 2 → ℂ) (diag : (S : M) * (g : M) * (↑S⁻¹ : M) = Matrix.diagonal d)
    (unit : ∀ i, ‖d i‖ = 1) (B : Module.End ℂ V)
    (act : ∀ v, (B v : M) = (g : M) * (v : M) * (↑g⁻¹ : M))
    (z : ℂ) (hz : B.HasEigenvalue z) :
    (∃ i j, z = d i / d j) ∧ ‖z‖ = 1 := by
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  let Y := (S : M) * (v : M) * (↑S⁻¹ : M)
  have hn : Y ≠ 0 := by
    intro h
    apply hv.2
    apply Subtype.ext
    have e := congrArg (fun X : M => (↑S⁻¹ : M) * X * (S : M)) h
    simpa only [Y, mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left,
      mul_zero, zero_mul] using e
  have hex : ∃ i j, Y i j ≠ 0 := by
    by_contra! h
    exact hn (Matrix.ext h)
  obtain ⟨i,j,hij⟩ := hex
  have e : (g : M) * (v : M) = z • ((v : M) * (g : M)) := by
    have ev : (g : M) * (v : M) * (↑g⁻¹ : M) = z • (v : M) := by
      rw [← act, hv.apply_eq_smul]
      rfl
    rw [← smul_mul_assoc, ← ev, mul_assoc, Units.inv_mul, mul_one]
  have eq : Matrix.diagonal d * Y = z • (Y * Matrix.diagonal d) := by
    rw [← diag]
    unfold Y
    simp only [mul_assoc, Units.inv_mul_cancel_left, ← mul_assoc (g : M) (v : M), e,
      smul_mul_assoc, mul_smul_comm]
  have entry := congrArg (fun X : M => X i j) eq
  simp only [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul] at entry
  have ratio : z = d i / d j := by
    apply (eq_div_iff (norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero))).mpr
    apply mul_right_cancel₀ hij
    rw [mul_assoc, mul_comm (d j), ← entry]
  refine ⟨⟨i,j,ratio⟩,?_⟩
  rw [ratio,norm_div,unit,unit,div_one]

theorem adjoint_root_disk {F : Type} [Field F] [NumberField F]
    (w : FinitePlace F) (b s : ℂ) (hb : ‖b‖ ≤ 1)
    (η t : ℝ) (hη : 0 < 1 - 3*η/4)
    (hs : ‖s - (2 + (t:ℂ)*Complex.I)‖ ≤ 1 + 3*η/4) :
    let q := (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
    0 < 1 - q ^ (-(1 - 3*η/4)) ∧
    1 - q ^ (-(1 - 3*η/4)) ≤ ‖1 - b * adjointPrimePower w s‖ := by
  intro q
  have hq : 1 < q := by
    unfold q
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hp : 0 < q := zero_lt_one.trans hq
  have lo := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hs)
  simp at lo
  have hn : ‖adjointPrimePower w s‖ = q ^ (-s.re) := by
    simpa [q, adjointPrimePower] using Complex.norm_cpow_eq_rpow_re_of_pos hp (-s)
  refine ⟨sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos hη)), ?_⟩
  apply le_trans _ (norm_sub_norm_le _ _)
  rw [norm_one,norm_mul,hn]
  apply sub_le_sub_left
  exact (mul_le_of_le_one_left (by positivity) hb).trans
    (Real.rpow_le_rpow_of_exponent_le hq.le (by linarith))

end QuadraticTwists.Hilbert.Hecke
