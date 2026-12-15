import QuadraticTwists.CrossCharacter

/-! # Theorem 20.3. Small primitive products and exclusion of exceptional pairs

An alternative to the Davenport argument is to apply the classical
zero-free region together with Siegel's ineffective bound for the
possible real zero. Here this classical input is stated for arbitrary
primitive nonprincipal characters. The shrinking disk needed by the
two-variable Mellin argument is then deduced uniformly. -/

noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.SmallProduct
open Real Filter Topology TraceError QuadraticTwists.Exceptions DirichletCharacter

/-- Classical zero-free region with Siegel's allowance for a real zero.
The constant is ineffective and independent of the modulus. -/
def Siegel : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → χ ≠ 1 →
      ∀ s : ℂ, ‖s-1‖ * (N:ℝ)^ε ≤ c → LFunction χ s ≠ 0

theorem radius_cost {A a K c q : ℝ} (hA : 0 < A) (ha : 0 < a) (hk : 1 < K)
    (hc : 0 < c) (hq : 0 ≤ q) (hsmall : q ≤ (log K)^A)
    (hlarge : 1/(c*a) ≤ (log K)^(1/4:ℝ)) :
    radius a K K * q^(1/(4*A)) ≤ c := by
  have hL := Real.log_pos hk
  have hε : 0 < 1/(4*A) := by positivity
  have hp : q^(1/(4*A)) ≤ (log K)^(1/4:ℝ) := by
    refine (Real.rpow_le_rpow hq hsmall hε.le).trans_eq ?_
    rw [← Real.rpow_mul hL.le,show A*(1/(4*A)) = 1/4 by field_simp; ring]
  have hq' := (div_le_iff₀ (by positivity : 0 < c*a)).mp hlarge
  unfold radius Exceptions.R
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity),Real.sqrt_eq_rpow]
  calc
    _ ≤ (log K)^(1/2:ℝ) * (log K)^(1/4:ℝ) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ ((log K)^(1/2:ℝ) * (log K)^(1/4:ℝ)) * ((log K)^(1/4:ℝ) * (c*a)) :=
      le_mul_of_one_le_right (by positivity) hq'
    _ = _ := by
      rw [← mul_assoc,← Real.rpow_add hL,← Real.rpow_add hL,
        show (1/2:ℝ)+1/4+1/4 = 1 by norm_num,Real.rpow_one]
      ring

theorem no_exception (R : ℕ → Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hs : Siegel) {A a : ℝ} (hA : 0 < A) (ha : 0 < a)
    (hk : Tendsto (fun k => K (left (R k))) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((analyticPair (R k) P hp).ψ.conductor:ℝ) ≤ (log (K (left (R k))))^A) :
    ∀ᶠ k in atTop, ∀ s : ℂ, ‖s-1‖ ≤ radius a (K (left (R k))) (K (left (R k))) →
      LFunction (analyticPair (R k) P hp).ψ.primitiveCharacter s ≠ 0 := by
  obtain ⟨c,hc,hz⟩ := hs (1/(4*A)) (by positivity)
  have hlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp
    (Real.tendsto_log_atTop.comp hk)
  filter_upwards [hq,hlim.eventually (eventually_ge_atTop (1/(c*a)))] with k hsmall hlarge
  have hn : (analyticPair (R k) P hp).ψ ≠ 1 :=
    twist_nonprincipal (Joint.first (R k)) (Joint.second (R k)) P hp (R k).distinct
  intro s h
  apply hz _ (primitiveCharacter_isPrimitive _) (Ratio.primitive_ne_one _ hn) s
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans
    (radius_cost hA ha (weight_gt _) hc (Nat.cast_nonneg _) hsmall hlarge)

end QuadraticTwists.Arithmetic.Sieve.SmallProduct
