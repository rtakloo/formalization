import QuadraticTwists.ResonatorMertens

/-! # Sharp lower bound by a geometric mesh in log p -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Large
open Real Filter Topology Finset Sieve
variable (P : Pair)

def reciprocal (p : ℕ) := 1 / ((p:ℝ) * log p)
def size (t b : ℝ) := ∑ p ∈ window P t b, reciprocal p

theorem size_add {t b r : ℝ} (ht : 0 < t) (hb : 1 ≤ b) (hr : 1 ≤ r) :
    size P t (r*b) = size P t b + size P (b*t) r := by
  have h₁ := pool_mono P (le_mul_of_one_le_left ht.le hb)
  have h₂ := pool_mono P (le_mul_of_one_le_left
    (mul_nonneg (zero_le_one.trans hb) ht.le) hr)
  rw [size,size,size,window,window,window,mul_assoc,sum_sdiff_eq_sub (h₁.trans h₂),
    sum_sdiff_eq_sub h₁,sum_sdiff_eq_sub h₂]
  ring

theorem weighted_interval (hm : MertensAP) {r η : ℝ} (hr : 1 < r) (he : η < 1) :
    ∀ᶠ t : ℝ in atTop, η*(r-1)/r^2 ≤ 2*t*size P t r := by
  filter_upwards [interval_lower P hm hr he,eventually_gt_atTop (0:ℝ)] with t ht hpos
  have hr0 := zero_lt_one.trans hr
  have hu : (∑ p ∈ window P t r, PrimeSum.a p) ≤ (r*t)^2 * size P t r := by
    rw [size,mul_sum]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨h,_,_,hl,hh⟩ := in_window P hp
    have hp' := Nat.cast_pos (α := ℝ) |>.mpr h.pos
    have hl' := hpos.trans hl
    rw [PrimeSum.a,reciprocal,← mul_div_assoc,mul_one,div_le_div_iff₀ hp' (by positivity)]
    have hsq := pow_le_pow_left₀ hl'.le hh 2
    linarith only [mul_le_mul_of_nonneg_right hsq hp'.le]
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hpos
  linarith only [ht,hu]

theorem mesh (hm : MertensAP) {r η : ℝ} (hr : 1 < r) (he : η < 1) (n : ℕ) :
    ∀ᶠ t : ℝ in atTop, η/r*(1-1/r^n) ≤ 2*t*size P t (r^n) := by
  have hr0 := zero_lt_one.trans hr
  induction n with
  | zero => exact Eventually.of_forall fun _ => by simp [size,window]
  | succ n ih =>
    have hb : 1 ≤ r^n := one_le_pow₀ hr.le
    filter_upwards [ih,eventually_gt_atTop (0:ℝ),
      (tendsto_id.const_mul_atTop (zero_lt_one.trans_le hb)).eventually
        (weighted_interval P hm hr he)] with t ht hp hl
    change η*(r-1)/r^2 ≤ 2*(r^n*t)*size P (r^n*t) r at hl
    rw [pow_succ',size_add P hp hb hr.le,mul_add]
    have eq : η/r*(1-1/(r*r^n)) = η/r*(1-1/r^n) + η*(r-1)/r^2/r^n := by
      field_simp; ring
    rw [eq]
    apply add_le_add ht
    rw [div_le_iff₀ (by positivity)]
    linarith only [hl]

theorem window_lower (hm : MertensAP) {β : ℝ} (hb : 0 < β) (hb' : β < 1) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ t : ℝ in atTop, β ≤ 2*t*size P t M := by
  obtain ⟨r,hr,hr'⟩ := exists_between (one_lt_inv₀ hb |>.mpr hb')
  rw [← one_div,lt_div_iff₀ hb] at hr'
  obtain ⟨η,he,he'⟩ := exists_between hr'
  have hr0 := zero_lt_one.trans hr
  have hx : β < η/r := (lt_div_iff₀ hr0).mpr (by linarith)
  have hz := ((tendsto_pow_atTop_atTop_of_one_lt hr).inv_tendsto_atTop.const_sub
    (1:ℝ)).const_mul (η/r)
  rw [sub_zero,mul_one] at hz
  obtain ⟨n,hn⟩ := (hz.eventually_const_lt hx).exists
  refine ⟨r^n,one_le_pow₀ hr.le,?_⟩
  filter_upwards [mesh P hm hr he' n] with t ht
  rw [one_div] at ht
  exact hn.le.trans ht

end QuadraticTwists.Arithmetic.Large
