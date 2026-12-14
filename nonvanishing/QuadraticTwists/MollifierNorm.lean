import QuadraticTwists.Linear
import QuadraticTwists.SharpLog

/-! # The harmonic norm of the sharp mollifier in §10

For the trace against the mollifier alone, the off-diagonal error has
arbitrary power saving. All coefficients may therefore be summed by
their absolute values. The logarithmic exponent comes from the diagonal.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open TraceError Real Finset Filter Topology Squarefree
open HarmonicBox (ix ix_pos ix_cast ix_inj)

/-- The diagonal is supported on equal Boolean divisors, since their
integer indices uniquely determine the divisors. -/
theorem mollifier_gram (B : Box) (hh : SecondStart.Hecke)
    (x : Divisor B.Place → ℝ) :
    mean B.J.F (fun i => (mix x B.monomial i)^2) =
      (∑ m, (x m)^2 / index B.p m) +
      ∑ m, ∑ n, x m * x n *
        (alpha B.J.D (ix B m) * alpha B.J.D (ix B n) * off B.J (ix B m) (ix B n)) := by
  have hmn (m n : Divisor B.Place) :
      x m * x n * mean B.J.F (fun i => B.monomial m i * B.monomial n i) =
        (if n = m then (x m)^2 / index B.p m else 0) +
        x m * x n * (alpha B.J.D (ix B m) * alpha B.J.D (ix B n) *
          off B.J (ix B m) (ix B n)) := by
    have htrace : mean B.J.F (fun i => B.monomial m i * B.monomial n i) =
        alpha B.J.D (ix B m) * alpha B.J.D (ix B n) * trace B.J (ix B m) (ix B n) := by
      unfold TraceError.trace mean
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      dsimp only
      rw [monomial_eq B m hh i,monomial_eq B n hh i]
      ring
    rw [htrace,off]
    by_cases he : n = m
    · subst n
      rw [if_pos rfl,if_pos rfl,← sq (alpha _ _),alpha_square,ix_cast]
      ring
    rw [if_neg he,if_neg (mt (ix_inj B).eq_iff.mp he),sub_zero,zero_add]
  have hsum : mean B.J.F (fun i => (mix x B.monomial i)^2) =
      ∑ m, ∑ n, x m * x n * mean B.J.F (fun i => B.monomial m i * B.monomial n i) := by
    unfold mean mix
    simp_rw [sq,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [hsum]
  simp_rw [hmn,sum_add_distrib]
  simp

theorem mollifier_gram_bound (B : Box) (hx : 1 ≤ B.X) (hh : SecondStart.Hecke)
    {E : ℝ} (he : 0 ≤ E)
    (ht : ∀ r n : ℕ, 0 < r → 0 < n → (r:ℝ) ≤ B.X → (n:ℝ) ≤ B.X → |off B.J r n| ≤ E) :
    mean B.J.F (fun i => (mix (sharp B.p B.X) B.monomial i)^2) ≤
      (∑ m, (sharp B.p B.X m)^2 / index B.p m) + (B.X^3)^2 * E := by
  rw [mollifier_gram B hh]
  apply add_le_add le_rfl
  let x := sharp B.p B.X
  have hr : (∑ m, |x m|)^2 * E ≤ (B.X^3)^2 * E :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _)
      (sharp_cost B hx) 2) he
  apply le_trans _ hr
  rw [sq,Finset.sum_mul,Finset.sum_mul]
  apply sum_le_sum
  intro m _
  rw [Finset.mul_sum,Finset.sum_mul]
  apply sum_le_sum
  intro n _
  dsimp only [x]
  by_cases hm : sharp B.p B.X m = 0
  · simp [hm]
  by_cases hn : sharp B.p B.X n = 0
  · simp [hn]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀
    (FirstMoment.character _ _) (abs_nonneg _) (FirstMoment.character _ _))).trans ?_
  exact ht _ _ (ix_pos B m) (ix_pos B n) (sharp_support B m hm) (sharp_support B n hn)


/-- Uniformly in the conductor and the set of excluded primes. The
local test factor is not included in this estimate. -/
theorem sharp_mix_norm {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2)
    (H : Petersson.Inputs) (E : PrimeEstimates) (hh : SecondStart.Hecke) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → ∀ P : Finset ℕ,
      let B := box J P a
      mean J.F (fun i => (mix (sharp B.p B.X) B.monomial i)^2) ≤ C*(log (K J))^5 := by
  obtain ⟨M,hM,hp⟩ := E
  have hm : 0 ≤ M := hM.1
  obtain ⟨D,K₁,hD,ht⟩ := Petersson.estimates 2 1 (by norm_num) (by norm_num) H
  have hd : 0 < D := zero_lt_one.trans_le hD
  refine ⟨((1+M)*2)^5+D,max K₁ (exp 1),by positivity,?_⟩
  intro J hk P
  let B := box J P a
  have hx : 1 ≤ B.X := valid J P ha
  have hk' := weight_gt J
  have hk0 := zero_lt_one.trans hk'
  have hl : 1 ≤ log (K J) := (Real.le_log_iff_exp_le hk0).mpr (max_le_iff.mp hk).2
  have h₁ : B.X * B.X ≤ K J := by
    change K J ^ a * K J ^ a ≤ K J
    rw [← Real.rpow_add hk0]
    exact (Real.rpow_le_rpow_of_exponent_le hk'.le
      (by linarith : a+a ≤ 1)).trans_eq (Real.rpow_one _)
  have h₂ : ∀ r n : ℕ, 0 < r → 0 < n → (r:ℝ) ≤ B.X → (n:ℝ) ≤ B.X →
      |off J r n| ≤ D*K J ^ (-(5:ℝ)) := by
    intro r n hr hn hrx hnx
    have hf := (ht J (max_le_iff.mp hk).1).2 r n (by exact_mod_cast hr) hn
    norm_num at hf
    exact hf ((mul_le_mul hrx hnx (Nat.cast_nonneg _) (zero_le_one.trans hx)).trans h₁)
  apply (mollifier_gram_bound B hx hh (by positivity) h₂).trans
  rw [add_mul]
  apply add_le_add
  · apply (sharp_square_log B hx hm hp).trans
    rw [← mul_pow]
    have hlog : Harmonic.ℒ B.X ≤ 2 * log (K J) := by
      change 1 + log (K J ^ a) ≤ _
      rw [Real.log_rpow hk0]
      nlinarith
    have hnn : 0 ≤ Harmonic.ℒ B.X := add_nonneg zero_le_one (Real.log_nonneg hx)
    rw [mul_assoc (1+M)]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hlog (by positivity)) _
  · apply le_trans _ (le_mul_of_one_le_right hd.le (one_le_pow₀ hl))
    calc
      _ = D * ((B.X * B.X)^3 * K J ^ (-(5:ℝ))) := by ring
      _ ≤ D * ((K J)^3 * K J ^ (-(5:ℝ))) := by
        gcongr
      _ ≤ D := by
        apply mul_le_of_le_one_right hd.le
        rw [← Real.rpow_natCast,← Real.rpow_add hk0]
        exact Real.rpow_le_one_of_one_le_of_nonpos hk'.le (by norm_num)

theorem mollifier_norm (J : ℕ → Instance) {a : ℝ} (ha : 0 < a) (ha' : a < 1/3)
    (H : Petersson.Inputs) (E : PrimeEstimates) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, mean (J k).F (fun i => ((box (J k) ∅ a).moll i)^2) ≤
      C*(log (K (J k)))^5 := by
  obtain ⟨C,K₀,hC,h⟩ := sharp_mix_norm ha (by linarith) H E hh
  refine ⟨C,hC,?_⟩
  filter_upwards [hw.eventually (eventually_ge_atTop K₀)] with k hk
  simpa only [Box.moll,Sieve.test,box,prod_empty,one_mul] using h (J k) hk ∅

end QuadraticTwists.Arithmetic.Sieve
