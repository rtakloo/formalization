import QuadraticTwists.ResonatorTransfer

/-! # Agreement primes for a fixed pair
We use only the standard logarithmic Mertens estimate for each
Dirichlet character. The character and the principal character have
the same modulus, so both vanish at the omitted primes.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Large
open Real Filter Topology Finset Sieve TraceError
open scoped Classical

def characterMass {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :=
  ∑ p ∈ primes (exp t), (χ p).re * PrimeSum.a p

/-- The first Mertens theorem in fixed progressions in its character form.
No uniformity in the modulus is assumed. -/
def MertensAP : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    Tendsto (fun t : ℝ => characterMass χ t / t) atTop
      (𝓝 (if χ = 1 then 1 else 0))

variable (P : Pair)

def ψ := (analyticPair P ∅ (by simp)).ψ

theorem psi_sq : (ψ P)^2 = 1 := by
  change (Exceptions.pairChar P.D₁.χ P.D₂.χ)^2 = 1
  rw [Exceptions.pairChar,mul_pow,← map_pow,← map_pow,P.D₁.quadratic,P.D₂.quadratic,
    map_one,map_one,mul_one]

def pool (t : ℝ) := (primes (exp t)).filter fun p : ℕ => ψ P p = 1

theorem pool_mass (t : ℝ) :
    2 * (∑ p ∈ pool P t, PrimeSum.a p) =
      characterMass (ψ P) t + characterMass ((ψ P)^2) t := by
  rw [pool,sum_filter,mul_sum,characterMass,characterMass,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [MulChar.pow_apply' _ (by norm_num : 2 ≠ (0:ℕ))]
  by_cases hu : IsUnit (p : ZMod (P.D₁.q*P.D₂.q))
  · have h : (ψ P p)^2 = 1 := by
      rw [← MulChar.pow_apply' _ (by norm_num : 2 ≠ (0:ℕ)),psi_sq]
      exact MulChar.one_apply hu
    rcases sq_eq_one_iff.mp h with he|he <;> norm_num [he]; ring
  · simp [(ψ P).map_nonunit hu]

theorem half_density (hm : MertensAP) :
    Tendsto (fun t : ℝ => 2 * (∑ p ∈ pool P t, PrimeSum.a p) / t) atTop (𝓝 1) := by
  have hn : ψ P ≠ 1 := twist_nonprincipal (Joint.first P) (Joint.second P) ∅ (by simp) P.distinct
  have h := (hm (ψ P)).add (hm ((ψ P)^2))
  rw [if_neg hn,if_pos (psi_sq P),zero_add] at h
  simpa only [pool_mass,add_div] using h

def window (t b : ℝ) := pool P (b*t) \ pool P t

theorem pool_mono {t u : ℝ} (htu : t ≤ u) : pool P t ⊆ pool P u := by
  intro p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨hp,hq⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
    ((mem_range.mp hp).trans_le (Nat.succ_le_succ (Nat.floor_mono (exp_le_exp.mpr htu)))),hq⟩,he⟩

theorem in_window {t b : ℝ} {p : ℕ} (h : p ∈ window P t b) :
    p.Prime ∧ ψ P p = 1 ∧ exp t < p ∧ t < log p ∧ log p ≤ b*t := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp h
  obtain ⟨hp,he⟩ := mem_filter.mp h
  have hp' := (mem_filter.mp hp).2
  have ht : exp t < p := by
    by_contra! hu
    exact h' (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_floor hu)),hp'⟩,he⟩)
  have hpos := Nat.cast_pos (α := ℝ) |>.mpr hp'.pos
  exact ⟨hp',he,ht,(lt_log_iff_exp_lt hpos).mpr ht,
    (log_le_iff_le_exp hpos).mpr (PrimeSum.prime_bounds hp).2⟩

theorem interval_lower (hm : MertensAP) {r η : ℝ} (hr : 1 < r) (he : η < 1) :
    ∀ᶠ t : ℝ in atTop, η*(r-1)*t ≤ 2 * ∑ p ∈ window P t r, PrimeSum.a p := by
  have hd := half_density P hm
  have hp := zero_lt_one.trans hr
  have hx := hd.comp (tendsto_id.atTop_mul_const hp)
  have hy := (hx.const_mul r).sub hd
  rw [mul_one] at hy
  filter_upwards [hy.eventually_const_lt (show η*(r-1) < r-1 by nlinarith),
    eventually_gt_atTop (0:ℝ)] with t ht hpos
  change η*(r-1) < r * (2 * (∑ p ∈ pool P (t*r), PrimeSum.a p) / (t*r)) -
    2 * (∑ p ∈ pool P t, PrimeSum.a p) / t at ht
  rw [window,sum_sdiff_eq_sub (pool_mono P (le_mul_of_one_le_left hpos.le hr.le))]
  rw [mul_comm r t]
  rw [← mul_div_assoc,mul_comm r (2*_ ),mul_div_mul_right _ _ hp.ne',← sub_div,
    lt_div_iff₀ hpos] at ht
  linarith

end QuadraticTwists.Arithmetic.Large
