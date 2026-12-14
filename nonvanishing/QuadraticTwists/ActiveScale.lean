import QuadraticTwists.RetainedScales

/-! # Uniform numerical constants on the active discriminant range -/
noncomputable section
namespace QuadraticTwists.Active
open Real Filter

def radius (k : ℝ) := k^(1/4:ℝ)

variable {k C U E B d ν : ℝ}

theorem scale_short (hk : 0 < k) (hr : 24576*π ≤ radius k)
    (hd : k/32 ≤ d) (hc : C ≤ 4*π*k^(3/2:ℝ)) :
    6*C*radius k ≤ d^2 := by
  have hp : 0 ≤ radius k := by unfold radius; positivity
  have he : k^(3/2:ℝ)*radius k*radius k = k^2 := by
    rw [radius, ← Real.rpow_add hk, ← Real.rpow_add hk,
      show (3/2:ℝ)+1/4+1/4 = 2 by norm_num,Real.rpow_two]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hd 2)
  have hh := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ k^(3/2:ℝ)*radius k)
  linarith only [he,hh,mul_le_mul_of_nonneg_right hc hp]

theorem scale_root (hk : 1 ≤ k) (hr : 24576*π ≤ radius k)
    (hc : C ≤ 4*π*k^(3/2:ℝ)) (hu : U ≤ C) :
    √U ≤ k^2 := by
  have hp := zero_lt_one.trans_le hk
  have hh := mul_le_mul_of_nonneg_right
    (show 4*π ≤ radius k by linarith [Real.pi_pos]) (by positivity : 0 ≤ k^(3/2:ℝ))
  rw [radius,← Real.rpow_add hp] at hh
  apply (sqrt_le_iff.mpr ⟨hp.le,(hu.trans hc).trans (hh.trans ?_)⟩).trans
    (le_self_pow₀ hk (by decide : (2:ℕ) ≠ 0))
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le hk (by norm_num)

theorem scale_power (hk : 1 ≤ k) {n : ℕ} (hn : 8 ≤ n) :
    k^2 ≤ (1+radius k)^n := by
  have hp := zero_lt_one.trans_le hk
  have hr : 0 ≤ radius k := by unfold radius; positivity
  calc
    _ = (radius k)^8 := by
      rw [radius,← Real.rpow_mul_natCast hp.le]
      norm_num
    _ ≤ (1+radius k)^8 := pow_le_pow_left₀ hr (by linarith) _
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hn

theorem radial_absorb (hu : 0 < U) (hn : 0 < ν) (hd : ν/32 ≤ d) :
    1/(8*√U) ≤ SaddleSum.radial d U ν := by
  have hp : 0 < d := by linarith
  unfold SaddleSum.radial
  rw [Real.le_sqrt (by positivity) (by positivity),div_pow,mul_pow,Real.sq_sqrt hu.le,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h : ν ≤ 64*π*d := by nlinarith [Real.two_le_pi]
  linarith only [mul_le_mul_of_nonneg_left h hu.le]

theorem scale_tail {x : ℝ} (hk : 1 ≤ k) (hx : 0 ≤ x) (hp : x ≤ B*SaddleSum.radial d U ν)
    (hd : 0 < d) (hc : d ≤ C) :
    x/k^2 ≤ B*C/(d*k^2)*SaddleSum.radial d U ν := by
  have hj := zero_lt_one.trans_le hk
  apply (div_le_div_of_nonneg_right hp (sq_nonneg _)).trans
  rw [div_le_iff₀ (by positivity : 0 < k^2),div_mul_eq_mul_div,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_right hc (mul_nonneg (hx.trans hp) (sq_nonneg k))
  linarith only [h]


/-- A common constant for the four angular costs in
`SaddleSum.FourierData`. The threshold is independent of E. -/
theorem scale (E : ℝ) (he : 0 < E) :
    ∃ B K₀ : ℝ, 32 ≤ B ∧ ∀ k C U d ν : ℝ, K₀ ≤ k → 4 ≤ k →
      k/2 ≤ ν → ν ≤ k → k/32 ≤ d → d ≤ 32*k → d ≤ C →
      C ≤ 4*π*k^(3/2:ℝ) → 1 ≤ U → U ≤ C →
      6*C*radius k ≤ d^2 ∧
      E ≤ 4*(ν/d)*B ∧
      E/√U * π ≤ B * SaddleSum.radial d U ν ∧
      (1/d*(E/√U/(1+radius k)^16))*π ≤ B*C/(d*k^2)*SaddleSum.radial d U ν ∧
      E*k^(-(4:ℝ)) + 2*π*(E/√U/(1+radius k)^18) ≤ B*C/(d*k^2)*SaddleSum.radial d U ν ∧
      E ≤ B := by
  obtain ⟨k₀,h₀⟩ := eventually_atTop.mp ((tendsto_rpow_atTop
    (show (0:ℝ) < 1/4 by norm_num)).eventually (eventually_ge_atTop (24576*π)))
  let B := 32 + 16*E + 8*(1+2*π)*E
  have hB : 32 ≤ B := by unfold B; linarith [show 0 < 8*(1+2*π)*E by positivity]
  have hB' : 16*E ≤ B := by unfold B; linarith [show 0 < 8*(1+2*π)*E by positivity]
  refine ⟨B,max 32 k₀,hB,?_⟩
  intro k C U d ν hk hk' hn hn' hd hd' hc hc' hu hu'
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hk
  have pk : 0 < k := by linarith
  have hk₁ : 1 ≤ k := by linarith
  have pu := zero_lt_one.trans_le hu
  have pr : 0 < √U := by positivity
  have pd : 0 < d := by linarith
  have pn : 0 < ν := by linarith
  have pb : 0 < B := by linarith
  have hr : 24576*π ≤ radius k := h₀ _ h₂
  have hm : (1+2*π)*(E/√U) ≤ B*SaddleSum.radial d U ν := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (radial_absorb pu pn (by linarith)) pb.le)
    rw [← mul_div_assoc, ← mul_div_assoc,mul_one,div_le_div_iff₀ pr (by positivity)]
    unfold B
    linarith only [pr, mul_pos he pr]
  have hπ : E/√U * π ≤ B*SaddleSum.radial d U ν := by
    apply le_trans _ hm
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) (by positivity)
  refine ⟨scale_short pk hr hd hc',?_,hπ,?_,?_,by linarith⟩
  · rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ pd]
    linarith only [mul_le_mul_of_nonneg_left hd' he.le,
      mul_le_mul_of_nonneg_left hB' pn.le,mul_le_mul_of_nonneg_right hn he.le]
  · apply le_trans _ (scale_tail hk₁ (by positivity) hπ pd hc)
    have ht : E/√U/(1+radius k)^16 ≤ E/√U/k^2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (scale_power hk₁ (by decide))
    rw [← div_mul_eq_mul_div (E/√U) (k^2) π]
    have hr : 0 < radius k := by unfold radius; positivity
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (by positivity) (show 1/d ≤ 1 from
        div_le_self (by norm_num) (by linarith))).trans ht) Real.pi_pos.le
  · refine le_trans ?_ (scale_tail hk₁ (by positivity) hm pd hc)
    have h₃ : E*k^(-(4:ℝ)) ≤ E/√U/k^2 := by
      rw [Real.rpow_neg pk.le,show k^(4:ℝ) = k^4 by norm_cast,
        ← div_eq_mul_inv,div_div]
      exact div_le_div_of_nonneg_left he.le (by positivity)
        ((mul_le_mul_of_nonneg_right (scale_root hk₁ hr hc' hu') (sq_nonneg k)).trans_eq (by ring))
    have h₄ : E/√U/(1+radius k)^18 ≤ E/√U/k^2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (scale_power hk₁ (by decide))
    exact (add_le_add h₃ (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 2*π))).trans_eq
      (by ring)


open Arithmetic Arithmetic.Sieve DoublePoisson SaddleGeometry SaddleSum

/-- The positive integer product of the signed frequencies and
the two spacing bounds give the lower bound on U uniformly. -/
theorem u_lower {η ξ : ℝ} (hx : ξ ≤ 1/20) (hg : 2*ξ < η) (hξ : 0 < ξ) :
    ∃ K₀ : ℝ, ∀ J : Instance, K₀ ≤ K J → ∀ Q v : ℕ,
      (Q:ℝ)^2*v ≤ K J^(1-η) → ∀ t, Candidate (Q^2*v) t →
      ∀ b ∈ CandidateSum.boxes J Q v ξ t, 1 ≤ SaddleGeometry.U Q t b := by
  obtain ⟨K₀,h₀⟩ := eventually_atTop.mp (Frequency.unit_spacing
    (show ξ < η by linarith))
  refine ⟨K₀,?_⟩
  intro J hk Q v hs t ht b hb
  have hQ := SaddleCut.q_pos ht
  have hv := SaddleCut.v_pos ht
  have hd : Window.Data (K J) Q v ξ := by
    refine ⟨(weight_gt J).le,by exact_mod_cast hQ,by exact_mod_cast hv,hs.trans ?_,hx⟩
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (weight_gt J).le
      (show 1-η ≤ 1 by linarith)
  have hw := (Window.criterion hd).mp (Finset.mem_filter.mp hb).1
  have hm := Frequency.of_retained J hQ hv (pm b) (pn b) hg hs _ hw
  rw [Nat.sub_add_cancel ht.1] at hm
  obtain ⟨h₁,h₂⟩ := h₀ _ hk _ _ _ _ _ hm
  unfold SaddleGeometry.U A B'
  rw [← freq_eq,← freq_eq,mul_mul_mul_comm]
  exact Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h₁ h₂)
    (by exact_mod_cast (show (1:ℤ) ≤ t.2.1*t.2.2 from ht.2.1)))

end QuadraticTwists.Active
