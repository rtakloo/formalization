import QuadraticTwists.ResonatorBits

/-! # Removing all eight cutoffs in the constant coefficient
The return walk is nonnegative. Absolute values permit independent
summation at every prime, even before imposing any sign on the twists.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Large
open Real Finset Resonance

def delta (m : ℕ) : ℝ := if m = 1 then 1 else 0
def start (r : ℕ) : ℝ := if r = 0 then 1 else 0

theorem delta_mul : Multiplicative delta := by
  refine ⟨by simp [delta],fun m n _ _ _ => ?_⟩
  by_cases hm : m = 1
  · simp [hm,delta]
  · simp [delta,hm]

theorem delta_prime {p : ℕ} (hp : p.Prime) : (fun r : ℕ => delta (p^r)) = start := by
  funext r
  cases r with
  | zero => simp [delta,start]
  | succ r =>
    have h : p^(r+1) ≠ 1 := ne_of_gt (one_lt_pow₀ hp.one_lt (by omega))
    simp [delta,start,h]

theorem walk_pos (k r : ℕ) : 0 ≤ walk start k r := by
  induction k generalizing r with
  | zero => simp only [walk,start]; split <;> norm_num
  | succ k ih =>
    cases r with
    | zero => exact ih 1
    | succ r => exact add_nonneg (ih _) (ih _)

def bits {d : ℕ} (b : Fin d → Bool) := ∑ j, bit (b j)
theorem bits_cons {d : ℕ} (a : Bool) (x : Fin d → Bool) :
    bits ((Fin.consEquiv (fun _ : Fin (d+1) => Bool)) (a,x)) = bit a + bits x := by
  simp [bits,Fin.sum_univ_succ,Fin.consEquiv]

theorem local_power (g : ℝ) (d r : ℕ) :
    (∑ b : Fin d → Bool, g^(bits b) * walk start (bits b) r) = Resonance.coeff g d r := by
  induction d generalizing r with
  | zero => simp [bits,walk,start,Resonance.coeff]
  | succ d ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (d+1) => Bool)).sum_comp,
      Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [bits_cons,bit,ite_true,Bool.false_eq_true,ite_false,zero_add,
      show (1:ℕ) + _ = _ + 1 from Nat.add_comm 1 _]
    cases r with
    | zero =>
      simp only [pow_succ',walk,mul_assoc,← mul_sum,ih,Resonance.coeff]
      ring
    | succ r =>
      simp only [pow_succ',walk,mul_assoc,mul_add,sum_add_distrib,← mul_sum,ih,Resonance.coeff]
      ring

variable {S : Finset ℕ} {d : ℕ}
theorem scalar_eq (a : ↥S → ℝ) (x : Fin d → Mask S) :
    (∏ j, scalar a (x j)) = ∏ p, (a p)^(degree x p) := by
  unfold scalar degree
  rw [prod_comm]
  exact prod_congr rfl fun _ _ => Finset.prod_pow_eq_pow_sum _ _ _

def flipMasks (S : Finset ℕ) (d : ℕ) : (Fin d → Mask S) ≃ (↥S → Fin d → Bool) where
  toFun x p j := x j p
  invFun b j p := b p j
  left_inv _ := rfl
  right_inv _ := rfl

theorem diagonal_le (hp : ∀ p ∈ S, Nat.Prime p) (N : ℝ) (a : ↥S → ℝ) (d : ℕ) :
    diagonal N a delta d ≤ ∏ p : ↥S, Resonance.coeff |a p| d 0 := by
  simp_rw [← local_power]
  rw [Fintype.prod_sum,← (flipMasks S d).sum_comp]
  apply sum_le_sum
  intro x _
  change _ ≤ ∏ p, |a p|^(degree x p) * walk start (degree x p) 0
  rw [prod_mul_distrib,← scalar_eq (fun p => |a p|) x]
  have hd (p : ↥S) : (fun r : ℕ => delta (p.val^r)) = start := delta_prime (hp _ p.property)
  simp_rw [hd]
  refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_)
    (prod_nonneg fun p _ => walk_pos _ _)
  rw [Finset.abs_prod]
  apply prod_le_prod (fun _ _ => abs_nonneg _)
  intro j _
  unfold cut scalar
  split
  · simp [Finset.abs_prod]
  · rw [abs_zero]; exact prod_nonneg fun _ _ => by positivity

theorem diagonal_eighth (hp : ∀ p ∈ S, Nat.Prime p) (N : ℝ) (a : ↥S → ℝ)
    (ha : ∀ p, |a p| ≤ 1) :
    diagonal N a delta 8 ≤ exp (322 * ∑ p, (a p)^2) := by
  apply (diagonal_le hp N a 8).trans
  simp_rw [eighth_exact]
  simpa only [abs_abs,sq_abs] using eighth_product (fun p => |a p|) (by simpa only [abs_abs] using ha)

end QuadraticTwists.Arithmetic.Large
