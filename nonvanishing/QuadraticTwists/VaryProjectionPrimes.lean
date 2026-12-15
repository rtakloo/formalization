import QuadraticTwists.VaryProjectionAbel
import QuadraticTwists.SmallProductCovariance

/-! Uniform prime windows for the moving projection (§20.3). -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VaryProjection
open Sieve Sieve.SmallProduct Finset Real Filter Topology
open QuadraticTwists.Exceptions DirichletCharacter
open scoped Classical

theorem partial_eq (R : Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    {X a t : ℝ} (hx : 1 < X) (hat : a ≤ t) (ht : t ≤ 2)
    (hi : (R.D₁.q:ℝ) ≤ X^a) (hj : (R.D₂.q:ℝ) ≤ X^a) :
    let f := realWeight (analyticPair R P hp).ψ.primitiveCharacter
    partialSum X R.D₁ R.D₂ a t = ∑ p ∈ primes (X^t), f p - ∑ p ∈ primes (X^a), f p := by
  intro f
  rw [partialSum,prefix_primes hx ht,prefix_primes hx (hat.trans ht),sum_filter,sum_filter,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp'
  have h := (mem_filter.mp hp').2
  by_cases hpa : time X p ≤ a
  · simp [hpa,hpa.trans hat,not_lt.mpr hpa]
  by_cases hpt : time X p ≤ t
  · have hpp : X^a < (p:ℝ) := by
      have hl : 0 < (p:ℝ) := by exact_mod_cast h.pos
      rw [← log_lt_log_iff (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _) hl,
        Real.log_rpow (zero_lt_one.trans hx)]
      exact (lt_div_iff₀ (log_pos hx)).mp (lt_of_not_ge hpa)
    have hu : IsUnit (p : ZMod (R.D₁.q * R.D₂.q)) := by
      apply (ZMod.isUnit_iff_coprime _ _).mpr
      apply Nat.Coprime.mul_right
      · exact h.coprime_iff_not_dvd.mpr (fun hd => not_le.mpr (hi.trans_lt hpp)
          (Nat.cast_le.mpr (Nat.le_of_dvd R.D₁.positive hd)))
      · exact h.coprime_iff_not_dvd.mpr (fun hd => not_le.mpr (hj.trans_lt hpp)
          (Nat.cast_le.mpr (Nat.le_of_dvd R.D₂.positive hd)))
    rw [if_pos ⟨lt_of_not_ge hpa,hpt⟩,if_pos hpt,if_neg hpa,sub_zero,pair_weight R P hp,
      induced_weight,if_pos hu]
  · simp [hpt,hpa]

theorem short_windows (R : ℕ → Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (sw : SW) {A θ : ℝ} (hA : 0 < A) (hθ : 0 < θ)
    (hk : Tendsto (fun k => K (left R k)) atTop atTop)
    (hi : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (hj : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (hq : ∀ᶠ k in atTop, ((analyticPair (R k) P hp).ψ.conductor:ℝ) ≤ (log (K (left R k)))^A)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 2) (l : Bool) (d : ℕ) :
    Tendsto (fun k => let X := K (left R k)^θ
      wm X (R k).D₁ (R k).D₂ (window X a b l) d) atTop (𝓝 0) := by
  have hx := (tendsto_rpow_atTop hθ).comp hk
  refine wm_limit hx ha hab ?_ l d
  have h := mul_pos hθ ha
  obtain ⟨C,_,hs⟩ := sw (2*A) (by positivity)
  have ht := (tendsto_rpow_atTop h).comp hk
  have hi' := subpower (fun n => Nat.cast_pos.mpr (R n).D₁.positive)
    (fun n => weight_gt (left R n)) hi h
  have hj' := subpower (fun n => Nat.cast_pos.mpr (R n).D₂.positive)
    (fun n => weight_gt (left R n)) hj h
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hi',hj',hq,ht.eventually (eventually_ge_atTop 2),
    (tendsto_log_atTop.comp hk).eventually (eventually_ge_atTop (1/(θ*a)^2)),
    ((tendsto_const_nhds (x := C)).div_atTop (tendsto_log_atTop.comp ht)).eventually_lt_const hε]
    with n h₁ h₂ hn hz he hC
  intro t htv
  simp only [Function.comp_apply] at he hz hC ⊢
  have hkn := weight_gt (left R n)
  have hkn' := zero_lt_one.trans hkn
  have hx' := one_lt_rpow hkn hθ
  let χ := (analyticPair (R n) P hp).ψ
  have hn' : χ ≠ 1 :=
    twist_nonprincipal (first (R n)) (second (R n)) P hp (R n).distinct
  have hbound : (χ.conductor:ℝ) ≤ (log (K (left R n)^(θ*a)))^(2*A) := by
    refine hn.trans ?_
    rw [Real.log_rpow hkn',Real.rpow_mul (mul_pos h (log_pos hkn)).le,Real.rpow_two,mul_pow]
    apply Real.rpow_le_rpow (log_pos hkn).le _ hA.le
    have he' := (div_le_iff₀ (pow_pos h 2)).mp he
    convert mul_le_mul_of_nonneg_right he' (log_pos hkn).le using 1 <;> ring
  have ez := Real.rpow_mul hkn'.le θ a
  rw [Real.dist_eq,zero_mul,zero_sub,abs_neg,partial_eq (R n) P hp hx' htv.1 (htv.2.trans hb)
    (h₁.trans_eq ez) (h₂.trans_eq ez),← ez]
  exact (hs χ.primitiveCharacter (primitiveCharacter_isPrimitive χ) (Ratio.primitive_ne_one χ hn')
    _ _ hz (ez.trans_le (Real.rpow_le_rpow_of_exponent_le hx'.le htv.1)) hbound).trans_lt hC

end QuadraticTwists.Arithmetic.Joint.VaryProjection
