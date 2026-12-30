import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Ring

/-! Lemma 3.2, step 1. The determinant of a local convergence factor. -/

namespace Manin
open Filter Topology Asymptotics Polynomial

private theorem bounded_finite_eval {α : Type*} {A : ℕ → α} {r : ℕ → ℝ}
    (hA : (Set.range A).Finite) (hr : Tendsto r atTop (𝓝 0))
    (F : α → ℝ → ℝ) (hF : ∀ a, ContinuousAt (F a) 0) :
    (fun n => F (A n) (r n)) =O[atTop] (fun _ => (1 : ℝ)) := by
  obtain ⟨C, hC⟩ := (hA.image (fun a => ‖F a 0‖)).bddAbove
  have hall : ∀ᶠ n in atTop, ∀ a ∈ Set.range A, ‖F a (r n)‖ ≤ C + 1 := by
    refine hA.eventually_all.mpr fun a ha => ?_
    have hle : ‖F a 0‖ ≤ C := hC (Set.mem_image_of_mem _ ha)
    exact ((hF a).tendsto.comp hr).norm.eventually_le_const
      (hle.trans_lt (lt_add_one C))
  refine IsBigO.of_bound (C + 1) ?_
  filter_upwards [hall] with n hn
  simpa only [norm_one, mul_one] using hn (A n) (Set.mem_range_self n)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exact remainder after the constant and linear terms of det(1 − x M). -/
theorem det_sub_trace_remainder (M : Matrix ι ι ℝ) (x : ℝ) :
    (1 - x • M).det - (1 - M.trace * x) =
      M.charpolyRev.divX.divX.eval x * x ^ (2 : ℕ) := by
  have heval : (1 - x • M).det = M.charpolyRev.eval x := by
    rw [Matrix.charpolyRev, ← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    rcases eq_or_ne i j with hij | hij <;> simp [hij, Matrix.one_apply] <;> exact mul_comm _ _
  have h0 := congrArg (eval x) (X_mul_divX_add M.charpolyRev)
  have h1 := congrArg (eval x) (X_mul_divX_add M.charpolyRev.divX)
  simp only [eval_add, eval_mul, eval_X, eval_C, coeff_zero_eq_eval_zero,
    Matrix.eval_charpolyRev] at h0
  simp only [eval_add, eval_mul, eval_X, eval_C, coeff_divX, zero_add,
    Matrix.coeff_charpolyRev_eq_neg_trace] at h1
  rw [heval, ← h0, ← h1]
  ring

/-- For Frobenius matrices with finite range, the determinant has a uniform
quadratic remainder and the trace is bounded. This includes rank zero. -/
theorem determinant_estimate {A : ℕ → Matrix ι ι ℝ} {r : ℕ → ℝ}
    (hA : (Set.range A).Finite) (hr : Tendsto r atTop (𝓝 0)) :
    ((fun n => (1 - r n • A n).det - (1 - (A n).trace * r n)) =O[atTop]
      (fun n => r n ^ (2 : ℕ))) ∧
    ((fun n => (A n).trace) =O[atTop] (fun _ => (1 : ℝ))) := by
  refine ⟨?_, bounded_finite_eval hA hr (fun M _ => M.trace) (fun _ => continuousAt_const)⟩
  have hb := bounded_finite_eval hA hr (fun M x => M.charpolyRev.divX.divX.eval x)
    (fun M => M.charpolyRev.divX.divX.continuousAt)
  have h2 : (fun n => r n ^ 2) =O[atTop] (fun n => r n ^ 2) := isBigO_refl _ _
  simpa only [det_sub_trace_remainder, one_mul] using hb.mul h2

end Manin
