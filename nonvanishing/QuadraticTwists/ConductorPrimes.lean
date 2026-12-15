import QuadraticTwists.RatioMajorant

/-!
# Prime sums over the divisors of a conductor

The §20.3 bound on 𝒢/𝒢(0,0), the deleted-factor bound of Theorem 20.3
and the proof of (MH) all use

    ∑_{p | n} (log p)/p ≪ 1 + log log 3n,    ∑_{p | n} 1/p ≤ log(1 + log log 3n) + O(1).

The manuscript obtains them from Mertens' estimates by splitting at
log 3n. Here both are proved unconditionally from Mathlib's
`primorial_le_4_pow`, with explicit constants, using the dyadic prime
blocks of `RatioMajorant`. The split is at 2^J with
J = ⌊log₂⌊log₂ n⌋⌋ + 1.
-/

noncomputable section
open Real Finset

namespace QuadraticTwists.Exceptions.Ratio

/-- θ(2^{k+1}) ≤ 2^{k+1} log 4, restricted to a dyadic block. -/
theorem pblock_log (k : ℕ) : ∑ p ∈ pblock k, Real.log p ≤ 2^(k+1) * Real.log 4 := by
  have hsum : ∑ p ∈ pblock k, Real.log p ≤ Real.log (primorial (2^(k+1))) := by
    rw [primorial, Nat.cast_prod, Real.log_prod]
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [pblock, mem_filter, Finset.mem_Ico] at hp
        simp only [mem_filter, Finset.mem_range]
        exact ⟨by omega, hp.2⟩
      · intro p hp _
        simp only [mem_filter] at hp
        exact Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
    · intro p hp; simp only [mem_filter] at hp; exact_mod_cast hp.2.ne_zero
  have hpos : (0:ℝ) < primorial (2^(k+1)) := by exact_mod_cast primorial_pos _
  refine hsum.trans ?_
  calc Real.log (primorial (2^(k+1))) ≤ Real.log ((4:ℝ)^(2^(k+1))) :=
        Real.log_le_log hpos (by exact_mod_cast primorial_le_4_pow _)
    _ = 2^(k+1) * Real.log 4 := by rw [Real.log_pow]; push_cast; ring

theorem log_four : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; push_cast; ring

/-- ∑_{p ∈ [2^k, 2^{k+1})} (log p)/p ≤ 4 log 2. -/
theorem pblock_logrecip (k : ℕ) : ∑ p ∈ pblock k, Real.log p / p ≤ 4 * Real.log 2 := by
  have h2k : (0:ℝ) < 2^k := by positivity
  calc ∑ p ∈ pblock k, Real.log p / p ≤ ∑ p ∈ pblock k, Real.log p / 2^k := by
        apply sum_le_sum; intro p hp
        simp only [pblock, mem_filter, Finset.mem_Ico] at hp
        have hp1 : (2:ℝ)^k ≤ p := by exact_mod_cast hp.1.1
        exact div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le))
          h2k hp1
    _ = (∑ p ∈ pblock k, Real.log p) / 2^k := by simp_rw [div_eq_mul_inv]; rw [Finset.sum_mul]
    _ ≤ (2^(k+1) * Real.log 4) / 2^k := div_le_div_of_nonneg_right (pblock_log k) h2k.le
    _ = 4 * Real.log 2 := by rw [log_four, pow_succ]; field_simp; ring

/-- Primes below 2^J, grouped by dyadic block. -/
theorem below_fiber {s : Finset ℕ} {J : ℕ} (hs : ∀ p ∈ s, p.Prime ∧ p < 2^J) (f : ℕ → ℝ)
    (hf : ∀ p, 0 ≤ f p) : ∑ p ∈ s, f p ≤ ∑ k ∈ range J, ∑ p ∈ pblock k, f p := by
  have hmap : ∀ p ∈ s, Nat.log 2 p ∈ range J := by
    intro p hp
    obtain ⟨hpr, hlt⟩ := hs p hp
    exact Finset.mem_range.mpr (Nat.log_lt_of_lt_pow hpr.ne_zero hlt)
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_le_sum; intro k _
  apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => hf p)
  intro p hp
  simp only [mem_filter] at hp
  obtain ⟨hps, hk⟩ := hp
  have hpr := (hs p hps).1
  simp only [pblock, mem_filter, Finset.mem_Ico]
  refine ⟨⟨?_, ?_⟩, hpr⟩
  · rw [← hk]; exact Nat.pow_log_le_self 2 hpr.ne_zero
  · rw [← hk]; exact Nat.lt_pow_succ_log_self (by norm_num) p

/-- ∑_{p < 2^J} (log p)/p ≤ 4 J log 2. -/
theorem small_logrecip {s : Finset ℕ} {J : ℕ} (hs : ∀ p ∈ s, p.Prime ∧ p < 2^J) :
    ∑ p ∈ s, Real.log p / p ≤ 4 * Real.log 2 * J := by
  refine (below_fiber hs _ (fun p => div_nonneg (Real.log_natCast_nonneg p)
    (Nat.cast_nonneg p))).trans ?_
  calc ∑ k ∈ range J, ∑ p ∈ pblock k, Real.log p / p ≤ ∑ k ∈ range J, 4 * Real.log 2 :=
        sum_le_sum fun k _ => pblock_logrecip k
    _ = 4 * Real.log 2 * J := by rw [sum_const, card_range, nsmul_eq_mul]; ring

theorem pblock_zero : pblock 0 = ∅ := by
  ext p
  simp only [pblock, mem_filter, Finset.mem_Ico, Finset.not_mem_empty, iff_false]
  rintro ⟨⟨h1, h2⟩, hp⟩
  norm_num at h1 h2
  have : p = 1 := by omega
  subst this; exact Nat.not_prime_one hp

/-- ∑_{p < 2^J} 1/p ≤ 8 log J. -/
theorem small_recip {s : Finset ℕ} {J : ℕ} (hs : ∀ p ∈ s, p.Prime ∧ p < 2^J) :
    ∑ p ∈ s, 1/(p:ℝ) ≤ 8 * Real.log J := by
  refine (below_fiber hs _ (fun p => by positivity)).trans ?_
  have hk (k : ℕ) : ∑ p ∈ pblock k, 1/(p:ℝ) ≤
      8 * (Real.log ((k:ℝ)+1) - Real.log k) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [pblock_zero]
    · refine (pblock_recip k hk).trans ?_
      have h := min_le_log_diff (a := 1) zero_le_one (k-1)
      have hc : ((k-1 : ℕ) : ℝ) + 1 = k := by
        rw [Nat.cast_sub hk]; push_cast; ring
      rw [hc, min_eq_left (by
        rw [div_le_one (by exact_mod_cast hk)]; exact_mod_cast hk)] at h
      have hc2 : (1:ℝ) + 1 * (k:ℝ) = (k:ℝ) + 1 := by ring
      have hc3 : (1:ℝ) + 1 * ((k-1 : ℕ) : ℝ) = k := by rw [one_mul, add_comm, hc]
      rw [hc2, hc3] at h
      rw [show (4:ℝ)/k = 4 * (1/k) by ring]
      linarith
  calc ∑ k ∈ range J, ∑ p ∈ pblock k, 1/(p:ℝ)
      ≤ ∑ k ∈ range J, 8 * (Real.log ((k:ℝ)+1) - Real.log k) := sum_le_sum fun k _ => hk k
    _ = 8 * Real.log J := by
        rw [← mul_sum]
        have := sum_range_sub (fun k : ℕ => Real.log (k:ℝ)) J
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, Real.log_zero, sub_zero] at this
        rw [this]

/-- The number of distinct prime factors is at most log₂ n. -/
theorem card_primeFactors_le (n : ℕ) : (n.primeFactors.card : ℝ) ≤ Nat.log 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h : 2^(n.primeFactors.card) ≤ n := by
    calc 2^(n.primeFactors.card) = ∏ _p ∈ n.primeFactors, 2 := by rw [prod_const]
      _ ≤ ∏ p ∈ n.primeFactors, p :=
          prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  exact_mod_cast Nat.le_log_of_pow_le (by norm_num) h

/-- Split level used below: 2^J exceeds log₂ n. -/
def splitJ (n : ℕ) : ℕ := Nat.log 2 (Nat.log 2 n) + 1

theorem splitJ_gt (n : ℕ) : Nat.log 2 n < 2^(splitJ n) :=
  Nat.lt_pow_succ_log_self (by norm_num) _

/-- ∑_{p | n} (log p)/p ≤ 4 log 2 · (⌊log₂⌊log₂ n⌋⌋ + 1) + log 2, i.e.
O(1 + log log 3n), with explicit constants. -/
theorem primeFactors_logrecip (n : ℕ) :
    ∑ p ∈ n.primeFactors, Real.log p / p ≤ 4 * Real.log 2 * splitJ n + Real.log 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity
  set J := splitJ n
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← sum_filter_add_sum_filter_not n.primeFactors (fun p => p < 2^J)]
  have h1 := small_logrecip (s := n.primeFactors.filter (fun p => p < 2^J)) (J := J)
    (fun p hp => by
      simp only [mem_filter] at hp; exact ⟨Nat.prime_of_mem_primeFactors hp.1, hp.2⟩)
  have h2J : (0:ℝ) < 2^J := by positivity
  have h2 : ∑ p ∈ n.primeFactors.filter (fun p => ¬ p < 2^J), Real.log p / p ≤
      Real.log n / 2^J := by
    calc ∑ p ∈ n.primeFactors.filter (fun p => ¬ p < 2^J), Real.log p / p
        ≤ ∑ p ∈ n.primeFactors, Real.log p / 2^J := by
          refine (sum_le_sum fun p hp => ?_).trans (sum_le_sum_of_subset_of_nonneg
            (filter_subset _ _) fun p hp _ => div_nonneg (Real.log_natCast_nonneg p) h2J.le)
          simp only [mem_filter, not_lt] at hp
          exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) h2J
            (by exact_mod_cast hp.2)
      _ = (∑ p ∈ n.primeFactors, Real.log p) / 2^J := by
          simp_rw [div_eq_mul_inv]; rw [Finset.sum_mul]
      _ ≤ Real.log n / 2^J :=
          div_le_div_of_nonneg_right (sum_log_primeFactors n hn.ne') h2J.le
  have h3 : Real.log n / 2^J ≤ Real.log 2 := by
    rw [div_le_iff₀ h2J]
    have hlog : Real.log n < ((Nat.log 2 n : ℝ) + 1) * Real.log 2 := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      have h' : (n:ℝ) < 2^(Nat.log 2 n + 1) := by exact_mod_cast this
      have := Real.log_lt_log (by exact_mod_cast hn) h'
      rw [Real.log_pow] at this; push_cast at this; linarith
    have hJ : (Nat.log 2 n : ℝ) + 1 ≤ 2^J := by exact_mod_cast splitJ_gt n
    nlinarith
  linarith

/-- ∑_{p | n} 1/p ≤ 8 log(⌊log₂⌊log₂ n⌋⌋ + 1) + 1, i.e.
log(1 + log log 3n) + O(1), with explicit constants. -/
theorem primeFactors_recip (n : ℕ) :
    ∑ p ∈ n.primeFactors, 1/(p:ℝ) ≤ 8 * Real.log (splitJ n) + 1 := by
  set J := splitJ n
  rw [← sum_filter_add_sum_filter_not n.primeFactors (fun p => p < 2^J)]
  have h1 := small_recip (s := n.primeFactors.filter (fun p => p < 2^J)) (J := J)
    (fun p hp => by
      simp only [mem_filter] at hp; exact ⟨Nat.prime_of_mem_primeFactors hp.1, hp.2⟩)
  have h2J : (0:ℝ) < 2^J := by positivity
  have h2 : ∑ p ∈ n.primeFactors.filter (fun p => ¬ p < 2^J), 1/(p:ℝ) ≤ 1 := by
    calc ∑ p ∈ n.primeFactors.filter (fun p => ¬ p < 2^J), 1/(p:ℝ)
        ≤ ∑ p ∈ n.primeFactors, 1/(2:ℝ)^J := by
          refine (sum_le_sum fun p hp => ?_).trans (sum_le_sum_of_subset_of_nonneg
            (filter_subset _ _) fun p _ _ => by positivity)
          simp only [mem_filter, not_lt] at hp
          exact one_div_le_one_div_of_le h2J (by exact_mod_cast hp.2)
      _ = n.primeFactors.card / (2:ℝ)^J := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 := by
          rw [div_le_one h2J]
          have := card_primeFactors_le n
          have hJ : (Nat.log 2 n : ℝ) < 2^J := by exact_mod_cast splitJ_gt n
          linarith
  linarith

/-- ∏_{p | n} (1-1/p)^{-1} ≤ e^2 · (⌊log₂⌊log₂ n⌋⌋ + 1)^16, a fixed power
of 1 + log log 3n. -/
theorem primeFactors_euler (n : ℕ) :
    ∏ p ∈ n.primeFactors, (1 - 1/(p:ℝ))⁻¹ ≤ Real.exp 2 * (splitJ n : ℝ)^16 := by
  have hpt : ∀ p ∈ n.primeFactors, (1 - 1/(p:ℝ))⁻¹ ≤ Real.exp (2 * (1/(p:ℝ))) := by
    intro p hp
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    set x := 1/(p:ℝ)
    have hx0 : 0 ≤ x := by positivity
    have hx : x ≤ 1/2 := by simp only [x]; gcongr
    -- (1-x)⁻¹ ≤ e^{2x} ⟺ e^{-2x} ≤ 1 - x, and e^{-2x} ≤ 1/(1+2x) ≤ 1 - x on [0,1/2]
    rw [inv_le_comm₀ (by linarith) (Real.exp_pos _), ← Real.exp_neg]
    have h := Real.add_one_le_exp (2*x)
    have he : Real.exp (-(2*x)) * Real.exp (2*x) = 1 := by rw [← Real.exp_add]; simp
    have hp : 0 < Real.exp (2*x) := Real.exp_pos _
    nlinarith [Real.exp_pos (-(2*x))]
  calc ∏ p ∈ n.primeFactors, (1 - 1/(p:ℝ))⁻¹ ≤ ∏ p ∈ n.primeFactors, Real.exp (2 * (1/(p:ℝ))) :=
        prod_le_prod (fun p hp => by
          have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          have : 1/(p:ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
          exact inv_nonneg.mpr (by linarith)) hpt
    _ = Real.exp (2 * ∑ p ∈ n.primeFactors, 1/(p:ℝ)) := by rw [← Real.exp_sum, mul_sum]
    _ ≤ Real.exp (2 * (8 * Real.log (splitJ n) + 1)) :=
        Real.exp_le_exp.mpr (by linarith [primeFactors_recip n])
    _ = Real.exp 2 * (splitJ n : ℝ)^16 := by
        have hJ : (0:ℝ) < splitJ n := by unfold splitJ; positivity
        rw [show 2 * (8 * Real.log (splitJ n) + 1) = 2 + ((16:ℕ):ℝ) * Real.log (splitJ n) by
          push_cast; ring, Real.exp_add, Real.exp_nat_mul, Real.exp_log hJ]

end QuadraticTwists.Exceptions.Ratio
