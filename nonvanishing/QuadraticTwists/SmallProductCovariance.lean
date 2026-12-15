import QuadraticTwists.SmallProductPrimes
import QuadraticTwists.DetectorSymmetry

/-! # Theorem 20.3. Off-diagonal Gaussian covariance

The full modulus can be much larger than the primitive conductor.
Control the removed primes on the log-log scale before invoking the
primitive prime estimate. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.SmallProduct
open Real Filter Topology Finset TraceError Joint Joint.ShortGaussian Joint.PrimeMoment
open QuadraticTwists.Exceptions DirichletCharacter
open scoped Classical

theorem induced_weight {N : ℕ} (χ : DirichletCharacter ℂ N) (p : ℕ) :
    realWeight χ p =
      if IsUnit (p : ZMod N) then realWeight χ.primitiveCharacter p else 0 := by
  unfold realWeight
  split
  · rename_i hu
    have h := MixedCharacter.unit_cast χ.primitiveCharacter (conductor_dvd_level χ) hu
    rw [← Ratio.changeLevel_primitive χ] at h
    rw [h]
  · rename_i hu
    simp [χ.map_nonunit hu]

theorem pair_weight (R : Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (p : ℕ) :
    wt R.D₁ R.D₂ p = realWeight (analyticPair R P hp).ψ p := by
  rw [wt,mixed_alpha_psi,realWeight,analytic_value,Complex.ofReal_re]

variable (R : ℕ → Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (E : PrimeEstimates) (sw : SW) {A : ℝ} (hA : 0 < A)
    (hk : Tendsto (fun k => K (left (R k))) atTop atTop)
    (hi : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (left (R k)))) atTop (𝓝 0))
    (hj : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (left (R k)))) atTop (𝓝 0))
    (hq : ∀ᶠ k in atTop, ((analyticPair (R k) P hp).ψ.conductor:ℝ) ≤ (log (K (left (R k))))^A)

include E sw hA hk hi hj hq

theorem moving_sum {y : ℕ → ℝ} (hy : ∀ᶠ n in atTop, 2 ≤ y n) :
    Tendsto (fun n => (∑ p ∈ primes (y n), wt (R n).D₁ (R n).D₂ p) / B (K (left (R n))))
      atTop (𝓝 0) := by
  let k := fun n => K (left (R n))
  let N := fun n => (R n).D₁.q * (R n).D₂.q
  let ψ := fun n => (analyticPair (R n) P hp).ψ
  have hpos (n) : 0 < N n := Nat.mul_pos (R n).D₁.positive (R n).D₂.positive
  have hN : ∀ᶠ n in atTop, (N n:ℝ) ≤ k n := by
    have hhalf : (0:ℝ)<1/2 := by norm_num
    have hi' := subpower (fun n => Nat.cast_pos.mpr (R n).D₁.positive)
      (fun n => weight_gt (left (R n))) hi hhalf
    have hj' := subpower (fun n => Nat.cast_pos.mpr (R n).D₂.positive)
      (fun n => weight_gt (left (R n))) hj hhalf
    filter_upwards [hi',hj'] with n h₁ h₂
    have hu := zero_lt_one.trans (weight_gt (left (R n)))
    unfold N k
    rw [Nat.cast_mul]
    exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq
      (by rw [← Real.rpow_add hu,add_halves,Real.rpow_one])
  have hd := deleted_limit E hk hpos hN
  have hn (n) : ψ n ≠ 1 :=
    twist_nonprincipal (Joint.first (R n)) (Joint.second (R n)) P hp (R n).distinct
  have hl := primitive_limit E sw hA hk hy (fun n => (ψ n).primitiveCharacter)
    (fun n => primitiveCharacter_isPrimitive _) (fun n => Ratio.primitive_ne_one _ (hn n)) hq
  have ht := hd.add hl.norm
  rw [norm_zero,add_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [(B_top.comp hk).eventually (eventually_gt_atTop 0)] with n hB
  change 0 < B (K (left (R n))) at hB
  simp only [Real.norm_eq_abs,abs_div,abs_of_pos hB,← add_div]
  refine div_le_div_of_nonneg_right ?_ hB.le
  have he := delete_error (S:=primes (y n)) (fun _ h => (mem_filter.mp h).2)
    (hpos n) (wt (R n).D₁ (R n).D₂) (realWeight (ψ n).primitiveCharacter)
    (realWeight_abs _) (fun p _ => (pair_weight (R n) P hp p).trans (induced_weight (ψ n) p))
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans he)

theorem moving_cross :
    Tendsto (fun n => cov (supportSet P (K (left (R n))))
      (ShortGaussian.coeff (R n).D₁ (K (left (R n))))
      (ShortGaussian.coeff (R n).D₂ (K (left (R n))))) atTop (𝓝 0) := by
  have hY := Y_top.comp hk
  have hs : ∀ᶠ n in atTop, ∀ p ∈ P, (p:ℝ) ≤ Y (K (left (R n))) :=
    (eventually_all_finset P).mpr fun p _ => hY.eventually (eventually_ge_atTop _)
  have hl := moving_sum R P hp E sw hA hk hi hj hq
    (y:=fun n => Y (K (left (R n)))) (hY.eventually (eventually_ge_atTop 2))
  let U := ∑ p ∈ P, 1/(p:ℝ)
  have ht := hl.norm.add ((tendsto_const_nhds (x := U)).div_atTop (B_top.comp hk))
  rw [norm_zero,zero_add] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [hs,(B_top.comp hk).eventually (eventually_gt_atTop 0)] with n hu hB
  change 0 < B (K (left (R n))) at hB
  have hsub : P ⊆ primes (Y (K (left (R n)))) := fun p h => mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hu p h))),hp p h⟩
  rw [cov_eq _ _ _ hB,supportSet,sum_sdiff_eq_sub hsub]
  simp only [Real.norm_eq_abs,abs_div,abs_of_pos hB,Function.comp_apply,← add_div]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add le_rfl
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => wt_abs _ _ p)))) hB.le

end QuadraticTwists.Arithmetic.Sieve.SmallProduct
