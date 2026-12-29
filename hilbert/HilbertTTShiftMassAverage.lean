import HilbertTTShiftAverage

/-! §27, v1 lines 6403–6409 and 6436–6456. Sum the Poisson bound for the
inner sum over the four-point set of z and over the nonzero shifts. The
average of the reciprocal bandwidths gives the term 1/L; the remainder
is summed with the same lattice count. Logarithms of polynomially
bounded lengths are converted to powers of 1+log K. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Real Finset Oscillation
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 1000000

theorem tt_log_poly {K a c x : ℝ} (hk : 1 ≤ K) (ha : 0 ≤ a)
    (hx : x ≤ c*K^a) :
    1+Real.logb 2 (max 1 x) ≤ (1+Real.logb 2 (max 1 c)+a/Real.log 2)*(1+Real.log K) := by
  have hk0 := zero_lt_one.trans_le hk
  have hKa : 1 ≤ K^a := one_le_rpow hk ha
  have hm : 0 < max 1 c := zero_lt_one.trans_le (le_max_left _ _)
  have hle : max 1 x ≤ max 1 c*K^a :=
    max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hKa)
      (hx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hKa)))
  have h1 := Real.logb_le_logb_of_le one_lt_two
    (zero_lt_one.trans_le (le_max_left 1 x)) hle
  rw [Real.logb_mul hm.ne' (zero_lt_one.trans_le hKa).ne'] at h1
  have h2 : Real.logb 2 (K^a) = a/Real.log 2*Real.log K := by
    rw [Real.logb,Real.log_rpow hk0]
    ring
  rw [h2] at h1
  have hl := Real.log_nonneg hk
  have hc0 := Real.logb_nonneg one_lt_two (le_max_left 1 c)
  have h2' : 0 ≤ a/Real.log 2 := div_nonneg ha (Real.log_nonneg one_le_two)
  nlinarith [mul_nonneg hc0 hl]

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem tt_shift_mass_average (I : FractionalIdeal (𝓞 F)⁰ F) :
    ∃ c : ℝ, 0 < c ∧ ∀ (A : Finset (InfinitePlace F))
    (k U W H J : InfinitePlace F → ℝ) (R Q Z Y : Finset F) (Ω : F → ℝ) (Φ : F → F → ℝ)
    (b P ε X : ℝ),
    (∀ v, 0 < U v) → (∀ v, 0 < W v) → (∀ v, 0 < H v) → (∀ v, 0 < J v) →
    (∀ x ∈ R, x ∈ groupOf I ∧ ∀ v, |arch IsTotallyReal.isReal x v| ≤ H v) →
    (∀ x ∈ Q, x ∈ groupOf I ∧ ∀ v, |arch IsTotallyReal.isReal x v| ≤ J v) →
    0 ≤ P → 0 ≤ ε → (Z.card:ℝ)*(∏ v, W v) ≤ b*X →
    (∀ h ∈ R.erase 0, ∀ j ∈ Q.erase 0, ∀ z ∈ ttStar Z h j,
      ‖∑ w ∈ Y, (Ω w:ℂ) * ttOsc (ttDoublePhase Φ h j z w)‖ ≤
        (∏ v, W v)*(P*(∏ v, max 1 (ttActualEll A k U W h j v))⁻¹+ε)) →
    let L := ∏ v ∈ A, max 1 (k v*√(min (U v) (W v)/max (U v) (W v))*(H v*J v)/
      (min (U v) (W v)*U v))
    ∑ h ∈ R.erase 0, ∑ j ∈ Q.erase 0, ttShiftMass Z Y Ω Φ h j ≤
      (∏ v, H v)*(∏ v, J v)*(b*X)*(c^2*4^Fintype.card (InfinitePlace F) *
      ((1+Real.logb 2 (max 1 (c*∏ v, H v)))*(1+Real.logb 2 (max 1 (c*∏ v, J v)))) ^
        Fintype.card (InfinitePlace F)*(P/L+ε)) := by
  obtain ⟨c,hc,hq⟩ := tt_qaverage I
  refine ⟨c,hc,?_⟩
  intro A k U W H J R Q Z Y Ω Φ b P ε X hu hw hH hJ hR hQ hP hε hZ hpois L
  have hW : 0 < ∏ v, W v := prod_pos fun v _ => hw v
  have hbX : 0 ≤ b*X := (mul_nonneg (Nat.cast_nonneg _) hW.le).trans hZ
  have e0 : ∀ h j : F, (∏ v, max 1 (ttActualEll ∅ k U W h j v))⁻¹ = (1:ℝ) := by
    intro h j
    simp [ttActualEll]
  have h0 : ∑ _h ∈ R.erase 0, ∑ _j ∈ Q.erase 0, (1:ℝ) ≤
      c^2*4^Fintype.card (InfinitePlace F)*((∏ v, H v)*(∏ v, J v)) *
      ((1+Real.logb 2 (max 1 (c*∏ v, H v)))*(1+Real.logb 2 (max 1 (c*∏ v, J v)))) ^
        Fintype.card (InfinitePlace F) := by
    have h' := hq ∅ k U W H J R Q hu hw hH hJ hR hQ
    simp only [e0,prod_empty,div_one] at h'
    exact h'
  have h1 := hq A k U W H J R Q hu hw hH hJ hR hQ
  have hinv (h j : F) : 0 ≤ (∏ v, max 1 (ttActualEll A k U W h j v))⁻¹ :=
    inv_nonneg.mpr (prod_nonneg fun v _ => zero_le_one.trans (le_max_left _ _))
  have hpt : ∀ h ∈ R.erase 0, ∀ j ∈ Q.erase 0, ttShiftMass Z Y Ω Φ h j ≤
      b*X*(P*(∏ v, max 1 (ttActualEll A k U W h j v))⁻¹+ε) := by
    intro h hh j hj
    have hb : 0 ≤ P*(∏ v, max 1 (ttActualEll A k U W h j v))⁻¹+ε :=
      add_nonneg (mul_nonneg hP (hinv h j)) hε
    calc
      ttShiftMass Z Y Ω Φ h j ≤ (ttStar Z h j).card •
          ((∏ v, W v)*(P*(∏ v, max 1 (ttActualEll A k U W h j v))⁻¹+ε)) :=
        sum_le_card_nsmul _ _ _ (hpois h hh j hj)
      _ = ((ttStar Z h j).card:ℝ) *
          ((∏ v, W v)*(P*(∏ v, max 1 (ttActualEll A k U W h j v))⁻¹+ε)) := nsmul_eq_mul _ _
      _ ≤ (Z.card:ℝ) *
          ((∏ v, W v)*(P*(∏ v, max 1 (ttActualEll A k U W h j v))⁻¹+ε)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _))
          (mul_nonneg hW.le hb)
      _ = (Z.card:ℝ)*(∏ v, W v)*(P*(∏ v, max 1 (ttActualEll A k U W h j v))⁻¹+ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hZ hb
  calc
    _ ≤ ∑ h ∈ R.erase 0, ∑ j ∈ Q.erase 0,
        b*X*(P*(∏ v, max 1 (ttActualEll A k U W h j v))⁻¹+ε) :=
      sum_le_sum fun h hh => sum_le_sum fun j hj => hpt h hh j hj
    _ = b*X*(P*(∑ h ∈ R.erase 0, ∑ j ∈ Q.erase 0,
          (∏ v, max 1 (ttActualEll A k U W h j v))⁻¹) +
        ε*∑ _h ∈ R.erase 0, ∑ _j ∈ Q.erase 0, (1:ℝ)) := by
      simp only [mul_sum,mul_add,sum_add_distrib,mul_one]
    _ ≤ b*X*(P*(c^2*4^Fintype.card (InfinitePlace F)*((∏ v, H v)*(∏ v, J v)/L) *
          ((1+Real.logb 2 (max 1 (c*∏ v, H v)))*(1+Real.logb 2 (max 1 (c*∏ v, J v)))) ^
            Fintype.card (InfinitePlace F)) +
        ε*(c^2*4^Fintype.card (InfinitePlace F)*((∏ v, H v)*(∏ v, J v)) *
          ((1+Real.logb 2 (max 1 (c*∏ v, H v)))*(1+Real.logb 2 (max 1 (c*∏ v, J v)))) ^
            Fintype.card (InfinitePlace F))) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 hP)
        (mul_le_mul_of_nonneg_left h0 hε)) hbX
    _ = _ := by ring

theorem tt_shift_mass_poly (I : FractionalIdeal (𝓞 F)⁰ F) :
    ∃ c : ℝ, 0 < c ∧ ∀ (A : Finset (InfinitePlace F))
    (k U W H J : InfinitePlace F → ℝ) (R Q Z Y : Finset F) (Ω : F → ℝ) (Φ : F → F → ℝ)
    (b P ε X K a : ℝ),
    (∀ v, 0 < U v) → (∀ v, 0 < W v) → (∀ v, 0 < H v) → (∀ v, 0 < J v) →
    (∀ x ∈ R, x ∈ groupOf I ∧ ∀ v, |arch IsTotallyReal.isReal x v| ≤ H v) →
    (∀ x ∈ Q, x ∈ groupOf I ∧ ∀ v, |arch IsTotallyReal.isReal x v| ≤ J v) →
    0 ≤ P → 0 ≤ ε → 0 ≤ X → (Z.card:ℝ)*(∏ v, W v) ≤ b*X →
    1 ≤ K → 0 ≤ a → (∏ v, H v) ≤ K^a → (∏ v, J v) ≤ K^a →
    (∀ h ∈ R.erase 0, ∀ j ∈ Q.erase 0, ∀ z ∈ ttStar Z h j,
      ‖∑ w ∈ Y, (Ω w:ℂ) * ttOsc (ttDoublePhase Φ h j z w)‖ ≤
        (∏ v, W v)*(P*(∏ v, max 1 (ttActualEll A k U W h j v))⁻¹+ε)) →
    let L := ∏ v ∈ A, max 1 (k v*√(min (U v) (W v)/max (U v) (W v))*(H v*J v)/
      (min (U v) (W v)*U v))
    let E := b*c^2*4^Fintype.card (InfinitePlace F) *
      (1+Real.logb 2 (max 1 c)+a/Real.log 2)^(2*Fintype.card (InfinitePlace F))
    E*(1+Real.log K)^(2*Fintype.card (InfinitePlace F))*ε ≤ (K^4)⁻¹ →
    ∑ h ∈ R.erase 0, ∑ j ∈ Q.erase 0, ttShiftMass Z Y Ω Φ h j ≤
      (∏ v, H v)*(∏ v, J v)*X *
      (E*P*(1+Real.log K)^(2*Fintype.card (InfinitePlace F))/L+(K^4)⁻¹) := by
  obtain ⟨c,hc,hq⟩ := tt_shift_mass_average I
  refine ⟨c,hc,?_⟩
  intro A k U W H J R Q Z Y Ω Φ b P ε X K a hu hw hH hJ hR hQ hP hε hX hZ hK ha hHK hJK
    hpois L E hsmall
  have h1 := hq A k U W H J R Q Z Y Ω Φ b P ε X hu hw hH hJ hR hQ hP hε hZ hpois
  have hW : 0 < ∏ v, W v := prod_pos fun v _ => hw v
  have hbX : 0 ≤ b*X := (mul_nonneg (Nat.cast_nonneg _) hW.le).trans hZ
  have hHp : 0 < ∏ v, H v := prod_pos fun v _ => hH v
  have hJp : 0 < ∏ v, J v := prod_pos fun v _ => hJ v
  have hL : 0 < L := prod_pos fun v _ => zero_lt_one.trans_le (le_max_left _ _)
  have l1 := tt_log_poly hK ha (mul_le_mul_of_nonneg_left hHK hc.le)
  have l2 := tt_log_poly hK ha (mul_le_mul_of_nonneg_left hJK hc.le)
  have n1 : 0 ≤ 1+Real.logb 2 (max 1 (c*∏ v, H v)) :=
    add_nonneg zero_le_one (Real.logb_nonneg one_lt_two (le_max_left _ _))
  have n2 : 0 ≤ 1+Real.logb 2 (max 1 (c*∏ v, J v)) :=
    add_nonneg zero_le_one (Real.logb_nonneg one_lt_two (le_max_left _ _))
  have hΛ : ((1+Real.logb 2 (max 1 (c*∏ v, H v)))*(1+Real.logb 2 (max 1 (c*∏ v, J v)))) ^
      Fintype.card (InfinitePlace F) ≤
      (1+Real.logb 2 (max 1 c)+a/Real.log 2)^(2*Fintype.card (InfinitePlace F)) *
      (1+Real.log K)^(2*Fintype.card (InfinitePlace F)) := by
    rw [← mul_pow,pow_mul]
    refine pow_le_pow_left₀ (mul_nonneg n1 n2) ?_ _
    calc
      _ ≤ ((1+Real.logb 2 (max 1 c)+a/Real.log 2)*(1+Real.log K)) *
          ((1+Real.logb 2 (max 1 c)+a/Real.log 2)*(1+Real.log K)) :=
        mul_le_mul l1 l2 n2 (n1.trans l1)
      _ = _ := by ring
  have hPL : 0 ≤ P/L+ε := add_nonneg (div_nonneg hP hL.le) hε
  have hpre : 0 ≤ (∏ v, H v)*(∏ v, J v)*(b*X)*(c^2*4^Fintype.card (InfinitePlace F)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hHp.le hJp.le) hbX) (by positivity)
  have hHJX : 0 ≤ (∏ v, H v)*(∏ v, J v)*X := mul_nonneg (mul_nonneg hHp.le hJp.le) hX
  calc
    _ ≤ (∏ v, H v)*(∏ v, J v)*(b*X)*(c^2*4^Fintype.card (InfinitePlace F) *
        ((1+Real.logb 2 (max 1 (c*∏ v, H v)))*(1+Real.logb 2 (max 1 (c*∏ v, J v)))) ^
          Fintype.card (InfinitePlace F)*(P/L+ε)) := h1
    _ = (∏ v, H v)*(∏ v, J v)*(b*X)*(c^2*4^Fintype.card (InfinitePlace F)) *
        (((1+Real.logb 2 (max 1 (c*∏ v, H v)))*(1+Real.logb 2 (max 1 (c*∏ v, J v)))) ^
          Fintype.card (InfinitePlace F)*(P/L+ε)) := by ring
    _ ≤ (∏ v, H v)*(∏ v, J v)*(b*X)*(c^2*4^Fintype.card (InfinitePlace F)) *
        ((1+Real.logb 2 (max 1 c)+a/Real.log 2)^(2*Fintype.card (InfinitePlace F)) *
          (1+Real.log K)^(2*Fintype.card (InfinitePlace F))*(P/L+ε)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΛ hPL) hpre
    _ = (∏ v, H v)*(∏ v, J v)*X *
        (E*P*(1+Real.log K)^(2*Fintype.card (InfinitePlace F))/L +
          E*(1+Real.log K)^(2*Fintype.card (InfinitePlace F))*ε) := by
      unfold E
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl hsmall) hHJX

end QuadraticTwists.Hilbert.Hecke
