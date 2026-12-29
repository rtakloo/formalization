import HilbertTTShiftCS
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! §27 lines 6335–6372. Normalize the two finite Cauchy estimates
without an upper bound on the horizontal averaging count. The two
diagonal terms use the product length bounds of the length split. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Real
open scoped Classical
set_option maxHeartbeats 1800000

theorem tt_shift_normalize (X H J C s j e n r u v M F : ℝ)
    (hx : 0 < X) (hh : 0 < H) (hj : 0 < J) (hc : 1 ≤ C)
    (hs : H ≤ C*s) (hj' : J ≤ C*j)
    (he0 : 0 ≤ e) (hn0 : 0 ≤ n) (hr0 : 0 ≤ r) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (hm : 0 ≤ M) (he : e ≤ C*X) (hn : n ≤ C*X) (hr : r ≤ C*H)
    (hu : u ≤ C*X) (hv : v ≤ C*X)
    (h : j*s^2*F^4 ≤ 2*e^2*(j*n^2 + r*u*(r*v+M))) :
    (F/X)^4 ≤ 2*C^9*(1/H^2+1/J+M/(H*J*X)) := by
  have hc0 := zero_lt_one.trans_le hc
  have hs0 := pos_of_mul_pos_right (hh.trans_le hs) hc0.le
  have hj0 := pos_of_mul_pos_right (hj.trans_le hj') hc0.le
  let Y := j*s^2*X^4
  have hy : 0 < Y := by unfold Y; positivity
  have h1 : e^2*(j*n^2) ≤ C^9*Y*(1/H^2) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    calc
      _ ≤ (C*X)^2*(j*(C*X)^2)*(C*s)^2 := by gcongr
      _ = C^6*Y := by unfold Y; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (by decide : 6 ≤ 9)) hy.le
  have h2 : e^2*(r*u*(r*v)) ≤ C^9*Y*(1/J) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ hj]
    calc
      _ ≤ (C*X)^2*((C*H)*(C*X)*((C*H)*(C*X)))*(C*j) := by gcongr
      _ ≤ (C*X)^2*((C*(C*s))*(C*X)*((C*(C*s))*(C*X)))*(C*j) := by gcongr
      _ = _ := by unfold Y; ring
  have h3 : e^2*(r*u*M) ≤ C^9*Y*(M/(H*J*X)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    calc
      _ ≤ (C*X)^2*((C*H)*(C*X)*M)*(H*(C*j)*X) := by gcongr
      _ ≤ (C*X)^2*((C*(C*s))*(C*X)*M)*((C*s)*(C*j)*X) := by gcongr
      _ = C^7*Y*M := by unfold Y; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hc (by decide : 7 ≤ 9)) hy.le) hm
  apply le_of_mul_le_mul_left _ hy
  calc
    _ = j*s^2*F^4 := by unfold Y; field_simp; ring
    _ ≤ _ := h
    _ ≤ _ := by linarith only [h1,h2,h3]

variable {L : Type} [AddCommGroup L]

theorem tt_qcs (Z W Y S R J Q D : Finset L) (E : Finset (L × L))
    (A B C : L → ℂ) (Φ : L → L → ℝ) (Ω : L → ℝ)
    (ha : ∀ z, ‖A z‖ ≤ 1) (hb : ∀ w, ‖B w‖ ≤ 1) (hc : ∀ x, ‖C x‖ ≤ 1)
    (hz : ∀ z ∉ Z, A z = 0) (hw : ∀ w ∉ W, B w = 0)
    (hy : W ⊆ Y) (ho : ∀ w, 0 ≤ Ω w) (ho' : ∀ w ∈ W, 1 ≤ Ω w)
    (hr : ∀ a ∈ S, ∀ b ∈ S, a-b ∈ R)
    (he : ∀ b ∈ S, ∀ z ∈ Z, ∀ w ∈ W, (z-b,w+b) ∈ E)
    (hq : ∀ a ∈ J, ∀ b ∈ J, a-b ∈ Q)
    (hd : ∀ b ∈ J, ∀ z ∈ Z, z-b ∈ D)
    (U V H I c : ℝ) (hu : 0 < U) (hv : 0 < V) (hh : 0 < H) (hi : 0 < I) (hc' : 1 ≤ c)
    (hs : H ≤ c*S.card) (hj : I ≤ c*J.card)
    (hE : (E.card:ℝ) ≤ c*(U*V)) (hn : (Z.card:ℝ)*W.card ≤ c*(U*V))
    (hR : ((R.erase 0).card:ℝ) ≤ c*H)
    (hD : (D.card:ℝ)*Y.card ≤ c*(U*V))
    (hΩ : (Z.card:ℝ)*(∑ w ∈ Y, Ω w) ≤ c*(U*V)) :
    (‖ttTriSum Z W A B C Φ‖/(U*V))^4 ≤ 2*c^9*(1/H^2+1/I+
      (∑ h ∈ R.erase 0, ∑ j ∈ Q.erase 0, ttShiftMass Z Y Ω Φ h j)/(H*I*(U*V))) := by
  have hs0 : S.Nonempty := card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp
    (pos_of_mul_pos_right (hh.trans_le hs) (zero_le_one.trans hc')))
  have hj0 : J.Nonempty := card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp
    (pos_of_mul_pos_right (hi.trans_le hj) (zero_le_one.trans hc')))
  have h := tt_two_shift_cs Z W Y S R J Q D E A B C Φ Ω ha hb hc hz hw hy ho ho'
    hs0 hr he hj0 hq hd
  exact tt_shift_normalize _ _ _ _ _ _ _ _ _ _ _ _ _ (mul_pos hu hv) hh hi hc' hs hj
    (by positivity) (by positivity) (by positivity) (by positivity)
    (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun w _ => ho w))
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
    hE hn hR hD hΩ h

theorem tt_qcs_diagonals {K τ G H J a B : ℝ} (hk : 1 ≤ K) (ht : 0 ≤ τ)
    (hg : 0 < G) (ha : 0 < a) (hb : 0 < B)
    (hh : a*G^2 ≤ B^2*H) (hj : a*(K^(-τ)*G^4) ≤ B*J) :
    1/H^2+1/J ≤ (B^4/a^2+B/a)*K^τ/G^4 := by
  have hk0 := zero_lt_one.trans_le hk
  have hH := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hh) (sq_nonneg B)
  have hJ := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hj) hb.le
  have h1 : 1/H^2 ≤ B^4/a^2*K^τ/G^4 := by
    refine le_trans (b:=B^4/a^2 * 1 / G^4) ?_ ?_
    · rw [mul_one,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [pow_le_pow_left₀ (by positivity) hh 2]
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.one_le_rpow hk ht) (by positivity)) (by positivity)
  have h2 : 1/J ≤ B/a*K^τ/G^4 := by
    rw [Real.rpow_neg hk0.le] at hj
    have h := mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ K^τ)
    rw [mul_assoc, mul_right_comm (K^τ)⁻¹,inv_mul_cancel₀ (by positivity)] at h
    rw [div_mul_eq_mul_div,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h]
  rw [add_mul,add_div]
  exact add_le_add h1 h2

theorem tt_qcs_gain {K τ G H J a B X C M F : ℝ} (hk : 1 ≤ K) (ht : 0 ≤ τ)
    (hg : 0 < G) (ha : 0 < a) (hb : 0 < B) (hc : 0 ≤ C)
    (hh : a*G^2 ≤ B^2*H) (hj : a*(K^(-τ)*G^4) ≤ B*J)
    (h : (F/X)^4 ≤ 2*C^9*(1/H^2+1/J+M/(H*J*X))) :
    (F/X)^4 ≤ 2*C^9*((B^4/a^2+B/a)*K^τ/G^4+M/(H*J*X)) :=
  h.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (tt_qcs_diagonals hk ht hg ha hb hh hj) _) (by positivity))

end QuadraticTwists.Hilbert.Hecke
