import QuadraticTwists.SmallProductCovariance

/-! # Uniform truncated Euler products in §20.3 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.SmallProduct
open Real Filter Topology Finset TraceError Joint DirichletCharacter
open QuadraticTwists.Exceptions
open scoped Classical

def EulerAtOne : Prop :=
  ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
    (∀ n : ℕ, (χ n).im = 0) →
    Tendsto (fun x : ℝ => ∏ p ∈ primes x, (1 - realWeight χ p)⁻¹)
      atTop (𝓝 ‖LFunction χ 1‖)

theorem local_exp {p : ℕ} (hp : Nat.Prime p) {u : ℝ} (hu : |u| ≤ 1/(p:ℝ)) :
    (1-u)⁻¹ ≤ exp (u + 2 * Aggregate.decay p) := by
  have h : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hp' : 0 < (p:ℝ) := by linarith
  have hh : u ≤ 1/2 := (le_abs_self _).trans (hu.trans (one_div_le_one_div_of_le (by norm_num) h))
  have hsq : u^2 ≤ Aggregate.decay p := by
    have ht := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs,div_pow,one_pow] at ht
    refine ht.trans (one_div_le_one_div_of_le (by positivity) ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_iff.mpr ⟨hp'.le,by nlinarith⟩)) hp'.le
  apply le_trans _ (Real.add_one_le_exp _)
  rw [← one_div,div_le_iff₀ (by linarith : 0 < 1-u)]
  nlinarith [mul_le_mul_of_nonneg_right hh (Aggregate.decay_nonneg p)]

theorem positive_factor {N : ℕ} (χ : DirichletCharacter ℂ N) {p : ℕ} (hp : Nat.Prime p) :
    0 < 1 - realWeight χ p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr (lt_of_le_of_lt ((le_abs_self _).trans (realWeight_abs χ p))
    ((div_lt_iff₀ (by linarith : 0 < (p:ℝ))).mpr (by linarith)))

theorem tail {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {x y M : ℝ}
    (_hx : 2 ≤ x) (hy : x ≤ y) (hn : (N:ℝ) ≤ x)
    (ht : |∑ p ∈ primes y, realWeight χ.primitiveCharacter p -
      ∑ p ∈ primes x, realWeight χ.primitiveCharacter p| ≤ M) :
    (∏ p ∈ primes y \ primes x, (1 - realWeight χ p)⁻¹) ≤ exp (M + 2 * Aggregate.Z) := by
  let S := primes y \ primes x
  have hprime (p) (h : p ∈ S) := (mem_filter.mp (mem_sdiff.mp h).1).2
  apply le_trans (prod_le_prod (fun p hp => (inv_pos.mpr (positive_factor χ (hprime p hp))).le)
    (fun p hp => local_exp (hprime p hp) (realWeight_abs χ p)))
  rw [← Real.exp_sum,Real.exp_le_exp,sum_add_distrib,← mul_sum]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (Aggregate.decay_sum _) (by norm_num))
  have he : ∀ p ∈ S, realWeight χ p = realWeight χ.primitiveCharacter p := by
    intro p hp
    have hl : x < p := by
      by_contra! h
      apply (mem_sdiff.mp hp).2
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h)),hprime _ hp⟩
    have hu : IsUnit (p : ZMod N) :=
      (ZMod.isUnit_iff_coprime _ _).mpr ((hprime p hp).coprime_iff_not_dvd.mpr
        (fun hd => (not_le.mpr hl) ((Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos N) hd)).trans hn)))
    rw [induced_weight,if_pos hu]
  rw [sum_congr rfl he, sum_sdiff_eq_sub (Typical.primes_subset hy)]
  exact (le_abs_self _).trans ht

theorem main_product (R : Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    {M x : ℝ} (hm : 0 ≤ M) (hM : HarmonicBox.MertensProduct M) (hx : 1 ≤ x) :
    (∏ p ∈ primes x, (1 - realWeight (analyticPair R P hp).ψ p)⁻¹) *
      (∏ p ∈ primes x \ P, ((p:ℝ) - MixedDiagonal.ψ R p) / (p-1 : ℝ)) ≤
        (1+M)*(1+log x) := by
  let χ := (analyticPair R P hp).ψ
  have hprime (p) (h : p ∈ primes x) : Nat.Prime p := (mem_filter.mp h).2
  have hpos (p) (h : p ∈ primes x) : (1:ℝ) < p := by exact_mod_cast (hprime _ h).one_lt
  rw [show primes x \ P = (primes x).filter (· ∉ P) by ext; simp,
    prod_filter,← prod_mul_distrib]
  apply le_trans (b := ∏ p ∈ primes x, exp (-log (1 - 1/(p:ℝ))))
  · apply Finset.prod_le_prod
    · intro p h
      have hu := positive_factor χ (hprime _ h)
      apply mul_nonneg (inv_nonneg.mpr hu.le)
      split
      · have hv := hpos _ h
        have hz : 0 < (p:ℝ) := by linarith
        rw [show (p:ℝ) - MixedDiagonal.ψ R p = p * (1 - realWeight χ p) by
          simp only [χ,realWeight,analytic_value,Complex.ofReal_re]; field_simp]
        exact div_nonneg (mul_nonneg hz.le hu.le) (by linarith)
      · exact zero_le_one
    intro p h
    have hv := hpos _ h
    have hz : 0 < (p:ℝ) := by linarith
    have hw : 0 < 1 - 1/(p:ℝ) := sub_pos.mpr ((div_lt_iff₀ hz).mpr (by linarith))
    rw [exp_neg,exp_log hw]
    split
    · have he : (1 - realWeight χ p) ≠ 0 := (positive_factor χ (hprime _ h)).ne'
      rw [show (p:ℝ) - MixedDiagonal.ψ R p = p * (1 - realWeight χ p) by
        simp only [χ,realWeight,analytic_value,Complex.ofReal_re]; field_simp]
      change (1 - realWeight χ p)⁻¹ * _ ≤ _
      apply le_of_eq
      have hh : (p:ℝ) - 1 ≠ 0 := by linarith
      field_simp
    · rw [mul_one]
      exact (inv_le_inv₀ (positive_factor χ (hprime _ h)) hw).mpr
        (sub_le_sub_left ((le_abs_self _).trans (realWeight_abs χ p)) 1)
  rw [← Real.exp_sum]
  have ht := Real.log_nonneg hx
  simpa only [Harmonic.ℒ,Real.exp_log (by positivity : 0 < (1+M)*(1+log x))] using
    Real.exp_le_exp.mpr (hM x hx)

theorem truncated (R : Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (ho : OrderedAtOne) (he : EulerAtOne) {M x C : ℝ}
    (hm : 0 ≤ M) (hM : HarmonicBox.MertensProduct M) (hx : 2 ≤ x)
    (hn : ((R.D₁.q * R.D₂.q:ℕ):ℝ) ≤ x)
    (ht : ∀ y, x ≤ y →
      |∑ p ∈ primes y, realWeight (analyticPair R P hp).ψ.primitiveCharacter p -
        ∑ p ∈ primes x, realWeight (analyticPair R P hp).ψ.primitiveCharacter p| ≤ C) :
    |Lproduct R| * (∏ p ∈ primes x \ P, ((p:ℝ) - MixedDiagonal.ψ R p) / (p-1 : ℝ)) ≤
      exp (C + 2 * Aggregate.Z) * ((1+M)*(1+log x)) := by
  let χ := (analyticPair R P hp).ψ
  have hχ : χ ≠ 1 := twist_nonprincipal (Joint.first R) (Joint.second R) P hp R.distinct
  have hl := he χ hχ (fun n => by simp [χ,analytic_value])
  rw [show LFunction χ 1 = _ from ordered_eq ho R P hp,Complex.norm_real,Real.norm_eq_abs] at hl
  apply le_of_tendsto (hl.mul_const _)
  filter_upwards [eventually_ge_atTop x] with y hy
  rw [← prod_sdiff (Typical.primes_subset hy),mul_assoc]
  have hx' := Real.log_nonneg (by linarith : 1 ≤ x)
  exact (mul_le_mul_of_nonneg_left (main_product R P hp hm hM (by linarith : 1 ≤ x))
    (prod_nonneg (s := primes y \ primes x) (fun p h =>
      (inv_pos.mpr (positive_factor χ (mem_filter.mp (mem_sdiff.mp h).1).2)).le))).trans
    (mul_le_mul_of_nonneg_right (tail χ hx hy hn (ht y hy)) (by positivity))

variable (R : ℕ → Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (E : PrimeEstimates) (sw : SW) {A : ℝ} (hA : 0 < A)
    (hk : Tendsto (fun k => K (left (R k))) atTop atTop)
    (hi : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (left (R k)))) atTop (𝓝 0))
    (hj : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (left (R k)))) atTop (𝓝 0))
    (hq : ∀ᶠ k in atTop, ((analyticPair (R k) P hp).ψ.conductor:ℝ) ≤ (log (K (left (R k))))^A)
include E sw hA hk hi hj hq
theorem truncated_uniform (ho : OrderedAtOne) (he : EulerAtOne) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      |Lproduct (R n)| * (∏ p ∈ primes (K (left (R n)) ^ a) \ P,
        ((p:ℝ)-MixedDiagonal.ψ (R n) p) / (p-1:ℝ)) ≤ C * log (K (left (R n))) := by
  obtain ⟨M,hm,hM⟩ := E
  obtain ⟨C,hC,hc⟩ := sw (2*A) (by positivity)
  have hm' := hm.1
  refine ⟨exp (C + 2 * Aggregate.Z) * (1+M) * (1+a), by positivity, ?_⟩
  have hi' := subpower (fun n => Nat.cast_pos.mpr (R n).D₁.positive)
    (fun n => weight_gt (left (R n))) hi (half_pos ha)
  have hj' := subpower (fun n => Nat.cast_pos.mpr (R n).D₂.positive)
    (fun n => weight_gt (left (R n))) hj (half_pos ha)
  have hL := Real.tendsto_log_atTop.comp hk
  have hx := (tendsto_rpow_atTop ha).comp hk
  filter_upwards [hi',hj',hq,hL.eventually (eventually_ge_atTop 1),
    hL.eventually (eventually_ge_atTop (1/a^2)),hx.eventually (eventually_ge_atTop 2),
    (Real.tendsto_log_atTop.comp hx).eventually (eventually_ge_atTop 1)]
    with n hn₁ hn₂ hq' hl hl' hx' hx''
  let k := K (left (R n))
  change 1 ≤ log k at hl
  change 1/a^2 ≤ log k at hl'
  change 2 ≤ k^a at hx'
  change 1 ≤ log (k^a) at hx''
  have hk' : 0 < k := zero_lt_one.trans (weight_gt _)
  have hN : (((R n).D₁.q * (R n).D₂.q:ℕ):ℝ) ≤ k^a := by
    rw [Nat.cast_mul]
    exact (mul_le_mul hn₁ hn₂ (by positivity) (by positivity)).trans_eq
      (by rw [← Real.rpow_add hk',add_halves])
  let χ := (analyticPair (R n) P hp).ψ
  have hb : (χ.conductor:ℝ) ≤ (log (k^a))^(2*A) := by
    rw [Real.log_rpow hk',Real.rpow_mul (by positivity : 0 ≤ a * log k),Real.rpow_two]
    apply hq'.trans
    apply Real.rpow_le_rpow (by linarith : 0 ≤ log k) _ hA.le
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity : 0 < a^2)).mp hl')
      (by linarith : 0 ≤ log k)]
  have hχ : χ ≠ 1 := twist_nonprincipal (Joint.first (R n)) (Joint.second (R n)) P hp (R n).distinct
  refine le_trans (truncated (R n) P hp ho he hm' hM hx' hN (C := C) ?_) ?_
  · intro y hy
    exact (hc χ.primitiveCharacter (primitiveCharacter_isPrimitive _)
      (Ratio.primitive_ne_one _ hχ) _ _ hx' hy hb).trans (div_le_self hC hx'')
  rw [Real.log_rpow hk']
  have hu : 1 + a * log k ≤ (1+a)*log k := by linarith
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ exp (C + 2 * Aggregate.Z) * (1+M))

end QuadraticTwists.Arithmetic.Sieve.SmallProduct
