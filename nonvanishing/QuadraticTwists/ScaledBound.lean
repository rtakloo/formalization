import QuadraticTwists.ScaledIndex
import QuadraticTwists.ScaledAtom
import QuadraticTwists.ScaledCost
import QuadraticTwists.ScaledTransfer
import QuadraticTwists.Pointwise

/-! # Leading sums over the full hyperbola

The triangle inequality is used after collecting the hyperbola variables.
There are two signs for each divisor of the common period. -/
noncomputable section
namespace QuadraticTwists.Scaled
open Finset Real MobiusBox SaddleMellin Aggregate Lattice
open Poisson (Period Primitive)
open Arithmetic Arithmetic.Sieve Arithmetic.TraceError
open scoped Classical

variable {Q : ℕ} {D E : Primitive} {i : Period Q D} {j : Period Q E}
variable {k C T R B : ℝ}

/-- Exact identity, before taking any absolute values. Each factor may
depend on the Mellin variables. The test γ need not split in u and v. -/
theorem rearrange (k R : ℝ) (i : Period Q D) (j : Period Q E)
    (f h : ℕ → ℕ → ℂ) (γ : ℕ → ℕ → ℂ) :
    (∑ u ∈ indices R, ∑ v ∈ indices (R/u), γ u v * contract k i j v f h) =
    ∑ g ∈ Q.divisors, ∑ s : Bool, ∑ u ∈ indices R, ∑ r ∈ domain (Q/g) ⌊R/u⌋₊,
      if free (Q/g) r ∧ primitive r then
        SaddleSum.coefficient i j r.2.2 (triple g s r) *
          summand k i j f h γ u r.2.2 (triple g s r) else 0 := by
  have hu (u : ℕ) :
      (∑ v ∈ indices (R/u), γ u v * contract k i j v f h) =
      ∑ g ∈ Q.divisors, ∑ s : Bool, ∑ r ∈ domain (Q/g) ⌊R/u⌋₊,
        if free (Q/g) r ∧ primitive r then
          SaddleSum.coefficient i j r.2.2 (triple g s r) *
            summand k i j f h γ u r.2.2 (triple g s r) else 0 := by
    rw [← reindex i j ⌊R/u⌋₊ (summand k i j f h γ u)]
    refine sum_congr rfl fun v _ => ?_
    rw [contract,Finset.mul_sum]
    refine sum_congr rfl fun t _ => ?_
    unfold bare summand
    ring
  simp_rw [hu]
  rw [sum_comm]
  exact sum_congr rfl fun g _ => sum_comm

theorem period_le {q R k : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ R) (hz : q^2*R ≤ k) : q ≤ k :=
  (le_self_pow₀ hq (by decide : 2 ≠ 0)).trans
    ((le_mul_of_one_le_right (sq_nonneg _) hr).trans hz)

theorem bill_nonneg (hk : 2 ≤ k) (hc : 1 ≤ C) (ht : 0 < T) (hq : 0 < (Q:ℝ))
    (hb : 0 ≤ B) : 0 ≤ bill k C T Q R B := by
  have hp := price_nonneg hk hc hq T R 1 1
  unfold bill boxCount
  positivity

theorem contract_bound (hk : 2 ≤ k) (hc : 1 ≤ C) (hr : 1 ≤ R) (hq : 1 ≤ (Q:ℝ))
    (hs : (Q:ℝ)^(4/3:ℝ)*R ≤ k^(2/3:ℝ)) (hz : (Q:ℝ)^2*R ≤ k)
    (vd : Differencing) (cf : FirstDerivative C) (ht : 0 < T)
    (htau : ∀ n : ℕ, (n:ℝ) ≤ 2*k → tau n ≤ T) (hb : 0 ≤ B) (H : Factors i j B)
    (f h : ℕ → ℕ → ℂ) (γ : ℕ → ℕ → ℂ)
    (hf : ∀ a b, ‖f a b‖ ≤ 1) (hh : ∀ c d, ‖h c d‖ ≤ 1)
    (hγ : ∀ u ∈ indices R, ∀ v ∈ indices (R/u), ‖γ u v‖ ≤ 8*π / ((u:ℝ)*√(v:ℝ))) :
    ‖∑ u ∈ indices R, ∑ v ∈ indices (R/u), γ u v * contract k i j v f h‖ ≤
      bill k C T Q R B := by
  have hq' := zero_lt_one.trans_le hq
  have hr' := zero_lt_one.trans_le hr
  let Y := (8*π / √(2*π*(k-1))) * B * (boxCount k * price k C T Q R 1 1 * Z^2)
  have hy : 0 ≤ Y := by
    have hp := price_nonneg hk hc hq' T R 1 1
    unfold Y boxCount
    positivity
  rw [rearrange]
  calc
    _ ≤ ∑ _g ∈ Q.divisors, ∑ _s : Bool, Y := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun g hg =>
        (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_))
      exact atom_bound hk hc hr' hq' (by exact_mod_cast Nat.div_le_self Q g)
        hs hz vd cf ht htau H hg s hf hh hγ
    _ = Q.divisors.card * (2:ℝ) * Y := by
      simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_bool,Nat.cast_ofNat,mul_assoc]
    _ ≤ _ := by
      have hd : (Q.divisors.card:ℝ) ≤ T := by
        rw [Pointwise.divisor_count]
        exact htau _ ((period_le hq hr hz).trans (by linarith))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (by norm_num)) hy

/-- A uniform estimate for the leading terms with the common period
visible. In particular the implicit constant is independent of the
number of repetitions of either character in that period. -/
theorem main_bound {A ε : ℝ} (hc : 1 ≤ C) (ha : 0 ≤ A) (he : 0 < ε)
    (vd : Differencing) (cf : FirstDerivative C)
    (H : MellinBounds.Inputs) (h : Cost.DivisorBound) :
    ∃ W K₀ : ℝ, 0 ≤ W ∧ ∀ J L : Instance, K J = K L → K₀ ≤ K J →
      ∀ {q : ℕ} (a : Period q (Gauss.data J.D)) (b : Period q (Gauss.data L.D)),
      ∀ R : ℝ, 1 ≤ R → (q:ℝ)^(4/3:ℝ)*R ≤ K J^(2/3:ℝ) → (q:ℝ)^2*R ≤ K J →
      ∀ B : ℝ, 0 ≤ B → B ≤ A*K J^(ε/2) → Factors a b B →
      ∀ β : ℕ → ℝ, (∀ r, |β r| ≤ 1) →
      |Hyperbola.pairSum R β (Hyperbola.entry J (SaddleSum.main J L (K J) a b))| ≤
        W * K J ^ (-(1/3:ℝ)+ε) * (q:ℝ)^(2/3:ℝ) * √R := by
  obtain ⟨W,K₀,hW,h₀,hh⟩ := absorb hc ha he h
  refine ⟨W,K₀,hW,?_⟩
  intro J L hJL hK q a b R hr hs hz B hB hb F β hβ
  obtain ⟨hl,T,ht,htau,hy⟩ := hh _ hK
  have hk := h₀.trans hK
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast SaddleSum.period_pos a
  have hq' := zero_lt_one.trans_le hq
  exact (transfer J L hJL a b hr hz hl H hβ (bill_nonneg hk hc ht hq' hB)
    (contract_bound hk hc hr hq hs hz vd cf ht htau hB F)).trans
      (hy q R B hq' (zero_lt_one.trans_le hr) hB hb)

end QuadraticTwists.Scaled
