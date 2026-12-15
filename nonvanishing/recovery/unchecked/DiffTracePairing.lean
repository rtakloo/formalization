import QuadraticTwists.DiffTraceJet

/-! The whole limiting D-polynomial of §21.1. The auxiliary index b
remembers the power of log m/T in the expansion of B_S(vm).
We retain the finite-degree coefficients until pairing them. -/
noncomputable section
namespace QuadraticTwists.DiffTrace
open Filter Topology Finset

def limitCoeff (j k b m n : ℕ) :=
  (j.factorial:ℝ) * (b.factorial * ec 1 (j+b+1-m)) * ec (-1) m *
  ((k.factorial:ℝ) * ec 1 (k-b-n) * ec (-1) n * ec (-1) b)

def pairing (j k : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (w : ℕ → ℕ → ℝ) :=
  ∑ b ∈ range (k+1), ∑ m ∈ range (j+b+2), ∑ n ∈ range (k-b+1), f b m n * w m n

/-- The weighted coefficients may themselves be convergent sequences. -/
theorem pairing_limit {T : ℕ → ℝ} {F G : ℕ → JetSeq} (ht : Tendsto T atTop atTop)
    (hf : converges F (ec 1)) (hg : converges G delta) (j k : ℕ)
    {W : ℕ → ℕ → ℕ → ℝ} {w : ℕ → ℕ → ℝ}
    (hw : ∀ m n, Tendsto (fun r => W r m n) atTop (𝓝 (w m n))) :
    Tendsto (fun r => pairing j k (fun b m n => uvCoeff j k b m n (T r) (F r) (G r)) (W r))
      atTop (𝓝 (pairing j k (limitCoeff j k) w)) := by
  exact tendsto_finset_sum _ fun b _ => tendsto_finset_sum _ fun m _ =>
    tendsto_finset_sum _ fun n _ => (coefficient_limit ht hf hg j k b m n).mul (hw m n)

theorem shift_sum (n : ℕ) (x : ℝ) :
    ∑ m ∈ range (n+1), ec 1 (n-m) * ec (-1) m * x^m = ec (1-x) n := by
  rw [show 1-x = -x + 1 by ring, ec_add]
  refine sum_congr rfl fun m _ => ?_
  rw [show -x = -1*x by ring]
  simp only [ec,mul_pow,div_eq_mul_inv]
  ring

theorem choose_factor {k b : ℕ} (hb : b ≤ k) (v : ℝ) :
    (k.factorial:ℝ)*ec (-1) b * ec (1-v) (k-b) =
      (k.choose b:ℝ)*(-1)^b*(1-v)^(k-b) := by
  rw [← Nat.choose_mul_factorial_mul_factorial hb]
  simp only [ec,Nat.cast_mul]
  field_simp; ring

theorem pairing_eq (j k : ℕ) (u v : ℝ) :
    pairing j k (limitCoeff j k) (fun m n => u^m * v^n) =
      ∫ x in u..1, (x-u)^j * (x-v)^k := by
  rw [← diagonal_eq]
  refine sum_congr rfl fun b hb => ?_
  rw [← choose_factor (Nat.le_of_lt_succ (mem_range.mp hb)),
    ← shift_sum,← shift_sum,Finset.mul_sum,Finset.mul_sum]
  conv_rhs => rw [mul_comm,Finset.sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun n _ => by unfold limitCoeff; ring

theorem diagonal_limit {T : ℕ → ℝ} {F G : ℕ → JetSeq} (ht : Tendsto T atTop atTop)
    (hf : converges F (ec 1)) (hg : converges G delta) (j k : ℕ) (u v : ℝ) :
    Tendsto (fun r => pairing j k (fun b m n => uvCoeff j k b m n (T r) (F r) (G r))
      (fun m n => u^m * v^n)) atTop (𝓝 (∫ x in u..1, (x-u)^j * (x-v)^k)) := by
  rw [← pairing_eq]
  exact pairing_limit ht hf hg j k (fun _ _ => tendsto_const_nhds)

end QuadraticTwists.DiffTrace
