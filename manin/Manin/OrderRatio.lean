import Manin.ReferenceCancellation
import Manin.DeterminantEstimate
import Mathlib.Analysis.Complex.Basic

/-! Lemma 3.2, step 1. The normalized order ratio and the inverse convergence factor. -/

namespace Manin
open Filter Topology Asymptotics

variable {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ] {A : ℕ → Matrix ι ι ℝ} {B : ℕ → Matrix κ κ ℝ}
  {C : ℕ → Matrix τ τ ℝ} {r : ℕ → ℝ}

/-- A quadratic correction to either normalized group order does not affect the
first-order cancellation with the inverse convergence factor. -/
theorem order_ratio_of_determinant_errors {G H : ℕ → ℝ}
    (hA : (Set.range A).Finite) (hB : (Set.range B).Finite) (hC : (Set.range C).Finite)
    (hr : Tendsto r atTop (𝓝 0)) (htr : ∀ n, (C n).trace = (B n).trace - (A n).trace)
    (hG : (fun n => G n - (1 - r n • A n).det) =O[atTop] (fun n => r n ^ (2 : ℕ)))
    (hH : (fun n => H n - (1 - r n • B n).det) =O[atTop] (fun n => r n ^ (2 : ℕ))) :
    ((fun n => G n / H n * (1 - r n • C n).det - 1) =O[atTop] (fun n => r n ^ (2 : ℕ))) ∧
      ((fun n => (1 - r n • C n).det - 1) =O[atTop] r) := by
  obtain ⟨ha, hta⟩ := determinant_estimate hA hr
  obtain ⟨hb, htb⟩ := determinant_estimate hB hr
  have hc := (determinant_estimate hC hr).1
  simp only [htr] at hc
  have hG' := hG.add ha
  have hH' := hH.add hb
  simp only [sub_add_sub_cancel] at hG' hH'
  obtain ⟨hp, hL⟩ := reference_cancellation (G := G) (H := H)
    (L := fun n => (1 - r n • C n).det) hr hta htb hG' hH' hc
  exact ⟨hp.congr_left (fun n => by rw [mul_div_assoc, mul_comm]), hL⟩

/-- Exact determinant case with three independent matrix dimensions. -/
theorem determinant_order_ratio
    (hA : (Set.range A).Finite) (hB : (Set.range B).Finite) (hC : (Set.range C).Finite)
    (hr : Tendsto r atTop (𝓝 0)) (htr : ∀ n, (C n).trace = (B n).trace - (A n).trace) :
    ((fun n => (1 - r n • A n).det / (1 - r n • B n).det * (1 - r n • C n).det - 1)
      =O[atTop] (fun n => r n ^ (2 : ℕ))) ∧
    ((fun n => (1 - r n • C n).det - 1) =O[atTop] r) := by
  apply order_ratio_of_determinant_errors (G := fun n => (1 - r n • A n).det)
    (H := fun n => (1 - r n • B n).det) hA hB hC hr htr
  all_goals simp only [sub_self]; exact isBigO_zero _ _

/-- Transfer the real factor estimate to a complex-valued weight. -/
theorem complex_order_factor {L : ℕ → ℝ} (hL : (fun n => L n - 1) =O[atTop] r) :
    (fun n => (L n : ℂ) - 1) =O[atTop] r := by
  obtain ⟨c, hc⟩ := hL.bound
  refine IsBigO.of_bound c ?_
  filter_upwards [hc] with n hn
  rwa [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]

end Manin
