import HilbertTTShiftCounts

/-! §27, v1 lines 6260–6261 and 6269–6273. The lattice count bounds the
trilinear sum by a constant times UV. Together with the saving in the
range G > K^τ this gives one normalized bound valid in both ranges. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation Real
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 1000000

theorem tt_trisum_trivial {L : Type} [AddCommGroup L] (Z W : Finset L) (A B C : L → ℂ)
    (Φ : L → L → ℝ) (ha : ∀ z, ‖A z‖ ≤ 1) (hb : ∀ w, ‖B w‖ ≤ 1) (hc : ∀ x, ‖C x‖ ≤ 1) :
    ‖ttTriSum Z W A B C Φ‖ ≤ (Z.card:ℝ)*W.card := by
  unfold ttTriSum
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ p ∈ Z ×ˢ W, ‖C (p.1+p.2) * (A p.1 * B p.2 * ttOsc (Φ p.1 p.2))‖ ≤ 1 := by
    intro p _
    have ho : ‖ttOsc (Φ p.1 p.2)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul,norm_mul,norm_mul,ho,mul_one]
    exact mul_le_one₀ (hc _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_le_one₀ (ha _) (norm_nonneg _) (hb _))
  refine (sum_le_card_nsmul _ _ _ h1).trans_eq ?_
  rw [nsmul_eq_mul,mul_one,card_product,Nat.cast_mul]

theorem tt_trilinear_ranges {N X K τ G D₀ bt : ℝ} (hX : 0 < X) (hG : 0 < G) (hK : 0 < K)
    (hD : 1 ≤ D₀) (hbt : 1 ≤ bt) (htriv : N ≤ bt*X)
    (hsave : K^τ < G → N/X ≤ D₀*K^τ/G) :
    N ≤ X*(bt*min 1 (D₀*K^τ/G)) := by
  have hτ : 0 < K^τ := rpow_pos_of_pos hK _
  rcases lt_or_le (D₀*K^τ/G) 1 with h|h
  · rw [min_eq_right h.le]
    have h' := (div_lt_one hG).mp h
    have hq := hsave ((le_mul_of_one_le_left hτ.le hD).trans_lt h')
    rw [div_le_iff₀ hX] at hq
    have hn : 0 ≤ D₀*K^τ/G :=
      div_nonneg (mul_nonneg (zero_le_one.trans hD) hτ.le) hG.le
    calc
      N ≤ D₀*K^τ/G*X := hq
      _ = X*(1*(D₀*K^τ/G)) := by ring
      _ ≤ X*(bt*(D₀*K^τ/G)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbt hn) hX.le
  · rw [min_eq_left h,mul_one,mul_comm]
    exact htriv

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem tt_trisum_lattice (I : FractionalIdeal (𝓞 F)⁰ F) {η : ℝ} (hη : 0 < η) :
    ∃ bt : ℝ, 1 ≤ bt ∧ ∀ (U W : InfinitePlace F → ℝ) (Z Ws : Finset F) (A B C : F → ℂ)
    (Φ : F → F → ℝ), (∀ v, 0 < U v) → (∀ v, 0 < W v) →
    η ≤ (∏ v, U v) → η ≤ (∏ v, W v) →
    (∀ z ∈ Z, z ∈ groupOf I ∧ ∀ v, |arch IsTotallyReal.isReal z v| ≤ 2*U v) →
    (∀ w ∈ Ws, w ∈ groupOf I ∧ ∀ v, |arch IsTotallyReal.isReal w v| ≤ 2*W v) →
    (∀ z, ‖A z‖ ≤ 1) → (∀ w, ‖B w‖ ≤ 1) → (∀ x, ‖C x‖ ≤ 1) →
    ‖ttTriSum Z Ws A B C Φ‖ ≤ bt*((∏ v, U v)*(∏ v, W v)) := by
  obtain ⟨Cs,hCs,hsym⟩ := tt_lattice_symmetric I
  let b := η⁻¹+Cs*2^Fintype.card (InfinitePlace F)
  have hb : 0 < b := by positivity
  have hcount : ∀ (U : InfinitePlace F → ℝ) (Z : Finset F), (∀ v, 0 < U v) →
      η ≤ (∏ v, U v) →
      (∀ z ∈ Z, z ∈ groupOf I ∧ ∀ v, |arch IsTotallyReal.isReal z v| ≤ 2*U v) →
      (Z.card:ℝ) ≤ b*∏ v, U v := by
    intro U Z hu hU hZ
    obtain ⟨s,hs,hn⟩ := hsym (fun v => 2*U v) (fun v => mul_nonneg zero_le_two (hu v).le)
    have hsub : Z ⊆ s := fun z hz' => (hs z).mpr (hZ z hz')
    have h1 : (Z.card:ℝ) ≤ s.card := Nat.cast_le.mpr (card_le_card hsub)
    rw [prod_mul_distrib,prod_const,card_univ] at hn
    have h2 : (1:ℝ) ≤ η⁻¹*∏ v, U v := by
      rw [inv_mul_eq_div]
      exact (one_le_div hη).mpr hU
    unfold b
    rw [add_mul]
    linarith [mul_assoc Cs ((2:ℝ)^Fintype.card (InfinitePlace F)) (∏ v, U v)]
  refine ⟨max 1 (b^2),le_max_left _ _,?_⟩
  intro U W Z Ws A B C Φ hu hw hU hW hZ hWs ha hb' hc
  have h1 := hcount U Z hu hU hZ
  have h2 := hcount W Ws hw hW hWs
  have hUp : 0 < ∏ v, U v := prod_pos fun v _ => hu v
  have hWp : 0 < ∏ v, W v := prod_pos fun v _ => hw v
  calc
    _ ≤ (Z.card:ℝ)*Ws.card := tt_trisum_trivial Z Ws A B C Φ ha hb' hc
    _ ≤ (b*∏ v, U v)*(b*∏ v, W v) :=
      mul_le_mul h1 h2 (Nat.cast_nonneg _) (mul_nonneg hb.le hUp.le)
    _ = b^2*((∏ v, U v)*(∏ v, W v)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_pos hUp hWp).le

end QuadraticTwists.Hilbert.Hecke
