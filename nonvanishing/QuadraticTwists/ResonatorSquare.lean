import QuadraticTwists.ResonatorEighth

/-! # Exact two-cutoff diagonals in the twisted moments -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Large
open Real Finset Sieve Resonance HarmonicBox
variable {S : Finset ℕ}

def paired (S : Finset ℕ) : (Fin 2 → Mask S) ≃ (↥S → State) where
  toFun x p := (x 0 p,x 1 p)
  invFun b j p := if j = 0 then (b p).1 else (b p).2
  left_inv x := by funext j p; fin_cases j <;> rfl
  right_inv b := by funext p; rfl

theorem log_num (hp : ∀ p ∈ S, Nat.Prime p) (x : Mask S) :
    log (num x) = ∑ p : ↥S, if x p then log p.val else 0 := by
  rw [num,encode,Nat.cast_prod,Real.log_prod _ _ (fun p _ =>
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (hp _ p.property).ne_zero))]
  exact sum_congr rfl fun p _ => by cases h : x p <;> simp [bit]

theorem local_square {a g j u : ℝ} {v : ℕ → ℝ} (h0 : v 0 = 1)
    (h1 : a * v 1 = j*u) (h2 : a^2 * v 2 = (2*j-1)*u^2) (hg : a^2 = g^2)
    (b c : Bool) :
    a^(bit b + bit c) * walk v (bit b + bit c) 0 = Resonance.weight j u g (b,c) := by
  cases b <;> cases c <;> norm_num [bit,walk,Resonance.weight,h0,h1]
  linarith only [h2,hg]

set_option maxHeartbeats 500000 in
theorem diagonal_square (hp : ∀ p ∈ S, Nat.Prime p) (P : Local ↥S)
    {N : ℝ} (hN : 0 < N) (a : ↥S → ℝ) (φ : ℕ → ℝ) (j : ℝ)
    (h0 : φ 1 = 1) (h1 : ∀ p : ↥S, a p * φ p.val = j * P.u p)
    (h2 : ∀ p : ↥S, (a p)^2 * φ (p.val^2) = (2*j-1)*(P.u p)^2)
    (hg : ∀ p, (a p)^2 = (P.g p)^2) (hl : ∀ p : ↥S, P.ℓ p = log p.val) :
    diagonal N a φ 2 = P.trunc j (log N) := by
  rw [diagonal,Local.trunc]
  rw [show (fun a b : ↥S => Classical.propDecidable (a = b)) =
    (inferInstance : DecidableEq ↥S) from Subsingleton.elim _ _]
  apply Fintype.sum_equiv (paired S)
  intro x
  have he (t : Bool) : P.length t (paired S x) ≤ log N ↔
      (num (x (if t then 0 else 1)):ℝ) ≤ N := by
    rw [← log_le_log_iff (Nat.cast_pos.mpr (show 0 < num (x (if t then 0 else 1)) from positive hp _)) hN,log_num hp]
    cases t <;> simp [Local.length,axis,paired,hl]
  simp only [he,Bool.false_eq_true,ite_false,ite_true]
  by_cases hx : (num (x 0):ℝ) ≤ N
  · by_cases hy : (num (x 1):ℝ) ≤ N
    · rw [if_pos ⟨hx,hy⟩]
      have hc (i : Fin 2) : cut N a (x i) = scalar a (x i) := by
        fin_cases i
        · exact if_pos hx
        · exact if_pos hy
      simp_rw [hc]
      rw [scalar_eq,← prod_mul_distrib]
      apply prod_congr rfl
      intro p _
      rw [degree,Fin.sum_univ_two]
      exact local_square (v := fun r => φ (p.val^r)) (by simpa using h0)
        (by simpa using h1 p) (h2 p) (hg p) _ _
    · simp [Fin.prod_univ_two,cut,hy]
  · simp [Fin.prod_univ_two,cut,hx]

theorem first_square (hp : ∀ p ∈ S, Nat.Prime p) (P : Local ↥S)
    {N : ℝ} (hN : 0 < N) (a : ↥S → ℝ) (X : Twist)
    (h : ∀ p : ↥S, a p * alpha X p.val = P.u p)
    (hg : ∀ p, (a p)^2 = (P.g p)^2) (hl : ∀ p : ↥S, P.ℓ p = log p.val) :
    diagonal N a (alpha X) 2 = P.trunc 1 (log N) := by
  apply diagonal_square hp P hN _ _ _ (alpha_one _) (by simpa using h) _ hg hl
  intro p
  rw [sq p.val,SecondStart.alpha_mul,← h]
  ring

theorem mixed_square (hp : ∀ p ∈ S, Nat.Prime p) (P : Local ↥S)
    {N : ℝ} (hN : 0 < N) (a : ↥S → ℝ) (X Y : Twist)
    (h : ∀ p : ↥S, a p * alpha X p.val = P.u p)
    (h' : ∀ p : ↥S, a p * alpha Y p.val = P.u p)
    (hg : ∀ p, (a p)^2 = (P.g p)^2) (hl : ∀ p : ↥S, P.ℓ p = log p.val) :
    diagonal N a (crossCoeff X Y) 2 = P.trunc 2 (log N) := by
  apply diagonal_square hp P hN _ _ _ (crossCoeff_one _ _) _ _ hg hl
  · intro p
    rw [crossCoeff_prime X Y (hp _ p.property),mul_add,h,h',two_mul]
  · intro p
    rw [crossCoeff_square X Y (hp _ p.property)]
    linear_combination (a p*alpha X p.val + P.u p + a p*alpha Y p.val) * h p +
      (a p*alpha Y p.val + 2*P.u p) * h' p

end QuadraticTwists.Arithmetic.Large
