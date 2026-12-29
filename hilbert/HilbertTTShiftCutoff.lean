import HilbertTTNarrowShift
import HilbertTTStrataUniform

/-! §27, v1 lines 6124–6165 and 6200–6209. After imposing the actual
box cutoff D ≤ K^6, one integer cutoff works for both shifted points
on the common lattice, independently of the ideal and the box.
This does not estimate the discarded tail. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "d" => Fintype.card (InfinitePlace F)
set_option maxHeartbeats 1200000

def ttBoxStretch (T : ℝ) (U W : V → ℝ) : ℝ :=
  ∏ v, max 1 (max (U v) (W v) / (T ^ (1/(d:ℝ))))

theorem tt_box_norm (K T : ℝ) (U W : V → ℝ) (x : F)
    (hk : 1 ≤ K) (ht : 1 ≤ T) (htu : T ≤ K ^ ((2:ℝ)/3))
    (hd : ttBoxStretch T U W ≤ K^6)
    (hx : ∀ v, |a₀ x v| < 2 * max (U v) (W v)) :
    (∏ v, |a₀ x v|) ≤ 2^d * K^7 := by
  let P := T ^ (1/(d:ℝ))
  have ht0 : 0 < T := zero_lt_one.trans_le ht
  have hp : 0 < P := by unfold P; positivity
  have hd0 : (d:ℝ) ≠ 0 := by positivity
  have hpow : P^d = T := by
    unfold P
    rw [← Real.rpow_mul_natCast ht0.le,div_mul_cancel₀ _ hd0,Real.rpow_one]
  have htk : T ≤ K := htu.trans ((Real.rpow_le_rpow_of_exponent_le hk
    (by norm_num : (2:ℝ)/3 ≤ 1)).trans_eq (Real.rpow_one K))
  have hk0 := zero_lt_one.trans_le hk
  let D := fun v => max 1 (max (U v) (W v) / P)
  have hu (v : V) : |a₀ x v| ≤ 2*P*D v := by
    rw [mul_assoc]
    exact (hx v).le.trans (mul_le_mul_of_nonneg_left
      ((div_le_iff₀' hp).mp (le_max_right _ _)) (by norm_num))
  calc
    _ ≤ ∏ v, 2*P*D v := prod_le_prod (fun _ _ => abs_nonneg _) (fun v _ => hu v)
    _ = 2^d * T * ttBoxStretch T U W := by
      rw [prod_mul_distrib,prod_const,card_univ,mul_pow,hpow]
      rfl
    _ ≤ 2^d * T * K^6 := mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ 2^d * K * K^6 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left htk (by positivity)) (by positivity)
    _ = _ := by ring

theorem tt_shift_cutoff (I : FractionalIdeal (𝓞 F)⁰ F) (C K : ℝ)
    (hc : 0 < C) (hk : 1 + C * 2^d ≤ K) :
    ∃ B : ℕ, (B:ℝ) ≤ K^(8:ℝ) ∧
    ∀ (T H : ℝ) (U W : V → ℝ) (α z y : F),
      1 ≤ T → T ≤ K^((2:ℝ)/3) → 1 ≤ H →
      (∀ v, T^(1/(d:ℝ))/H ≤ a₀ α v) →
      z ∈ groupOf I → y ∈ groupOf I → z ≠ 0 → y ≠ 0 → z+y = α →
      (∀ v, U v ≤ |a₀ z v| ∧ |a₀ z v| < 2*U v) →
      (∀ v, W v ≤ |a₀ y v| ∧ |a₀ y v| < 2*W v) →
      ttBoxStretch T U W ≤ K^6 →
      ttStrataPoint I C B z ∧ ttStrataPoint I C B y ∧ z+y = α ∧
        ∀ v, T^(1/(d:ℝ)) ≤ 4*H*max (U v) (W v) := by
  have hpos : 0 < C * 2^d := by positivity
  have hk1 : 1 ≤ K := by linarith
  have hk0 := zero_lt_one.trans_le hk1
  let B := ⌈C * 2^d * K^7⌉₊
  have hb : (B:ℝ) ≤ K^(8:ℝ) := by
    have h7 : 1 ≤ K^7 := one_le_pow₀ hk1
    have h := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ K^7)
    have he : (B:ℝ) < C * 2^d * K^7 + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [show (8:ℝ) = (↑(8:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    linarith
  refine ⟨B,hb,?_⟩
  intro T H U W α z y ht htu hH ha hz hy hz0 hy0 hs hu hw hd
  have aux (x : F) (h : ∀ v, |a₀ x v| < 2*max (U v) (W v)) :
      C * (∏ v, |a₀ x v|) ≤ (B:ℝ) := by
    refine (mul_le_mul_of_nonneg_left (tt_box_norm K T U W x hk1 ht htu hd h) hc.le).trans ?_
    rw [← mul_assoc]
    exact Nat.le_ceil _
  refine ⟨⟨hz,hz0,aux z (fun v => (hu v).2.trans_le
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))⟩,
    ⟨hy,hy0,aux y (fun v => (hw v).2.trans_le
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))⟩,hs,?_⟩
  intro v
  have hv : a₀ α v = a₀ z v + a₀ y v := by rw [← hs]; simp [arch]
  have hle : a₀ α v ≤ 4*max (U v) (W v) := by
    linarith [(hu v).2,(hw v).2,le_abs_self (a₀ z v),le_abs_self (a₀ y v),
      le_max_left (U v) (W v),le_max_right (U v) (W v)]
  have ht' := (div_le_iff₀ (zero_lt_one.trans_le hH)).mp ((ha v).trans hle)
  linarith

end QuadraticTwists.Hilbert.Hecke
