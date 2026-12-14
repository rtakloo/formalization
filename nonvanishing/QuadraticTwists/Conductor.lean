import QuadraticTwists.PrimeSum
import Mathlib.Data.Nat.Factorization.Basic

/-! # Prime exclusions for a moving conductor -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Real Finset Filter Topology

def localLog (P : Finset ℕ) := ∑ p ∈ P, Real.log (p:ℝ)

theorem localLog_nonneg (P : Finset ℕ) : 0 ≤ localLog P := by
  apply sum_nonneg
  intro p _
  rcases Nat.eq_zero_or_pos p with h|h
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast h)

theorem forbidden_eq (J : Instance) (P : Finset ℕ) :
    forbidden J P = P ∪ J.D.q.primeFactors := by
  unfold forbidden
  congr 1
  ext p
  rw [mem_filter,Nat.mem_primeFactors]
  refine ⟨fun h => ⟨(mem_filter.mp h.1).2,h.2,J.D.positive.ne'⟩,?_⟩
  rintro ⟨hp,hd,_⟩
  exact ⟨mem_filter.mpr ⟨mem_range.mpr (by
    rw [Nat.floor_natCast]
    exact Nat.lt_succ_of_le (Nat.le_of_dvd J.D.positive hd)),hp⟩,hd⟩

theorem prime_log {n : ℕ} (hn : 0 < n) :
    localLog n.primeFactors ≤ Real.log n := by
  have he (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < (p:ℝ) := by
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
  rw [localLog,← Real.log_prod _ _ (fun p h => (he p h).ne')]
  exact Real.log_le_log (prod_pos he) (by
    simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)))

def budget (J : Instance) (P : Finset ℕ) : ℝ :=
  1 + localLog P + Real.log J.D.q

theorem budget_one (J : Instance) (P : Finset ℕ) : 1 ≤ budget J P := by
  have h : 1 ≤ (J.D.q:ℝ) := by exact_mod_cast J.D.positive
  unfold budget
  linarith [localLog_nonneg P,Real.log_nonneg h]

theorem budget_bound (J : Instance) (P : Finset ℕ) : localLog (forbidden J P) ≤ budget J P := by
  rw [forbidden_eq,budget]
  have he : localLog (P ∪ J.D.q.primeFactors) + localLog (P ∩ J.D.q.primeFactors) =
      localLog P + localLog J.D.q.primeFactors := Finset.sum_union_inter
  linarith [localLog_nonneg (P ∩ J.D.q.primeFactors),prime_log J.D.positive]

theorem budget_growth (J : ℕ → Instance) (P : Finset ℕ) {δ M : ℝ}
    (hd : 0 ≤ δ) (hm : 0 < M) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q : ℝ) ≤ M * K (J k) ^ δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, budget (J k) P ≤ C * Real.log (K (J k)) := by
  have hl := localLog_nonneg P
  refine ⟨1 + localLog P + |Real.log M| + δ,by positivity,?_⟩
  filter_upwards [hq,(Real.tendsto_log_atTop.comp hw).eventually (eventually_ge_atTop 1)]
    with k hk ht
  change 1 ≤ log (K (J k)) at ht
  have hp : 0 < K (J k) := zero_lt_one.trans (weight_gt _)
  have hq' : 0 < ((J k).D.q : ℝ) := by exact_mod_cast (J k).D.positive
  have h := Real.log_le_log hq' hk
  rw [Real.log_mul hm.ne' (Real.rpow_pos_of_pos hp _).ne',Real.log_rpow hp] at h
  unfold budget
  nlinarith [le_abs_self (Real.log M),
    mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1 + localLog P + |Real.log M|)]

end QuadraticTwists.Arithmetic.Sieve
