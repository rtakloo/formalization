import HilbertWWShells
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! §§24–25. Open WW cell on a dyadic box in the scaled variables
kᵥ² tᵥ. M is N(b)m/K². Count first, then use nonemptiness to
increase the volume exponent. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Boxes
open Real Finset
variable {V α : Type*} [Fintype V] [DecidableEq V]

theorem cell_bound (v : V) (s : Finset α) (X : α → V → ℝ) (a : V → ℤ)
    (f : α → ℂ) {M C e : ℝ} (hm : 0 < M) (hc : 0 ≤ C) (he : e < 1/2)
    (box : ∀ x ∈ s, ∀ j, |X x j| ≤ side (a j))
    (sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1/M ≤ ∏ j, |X x j-X y j|)
    (hn : ∀ x ∈ s, 1/M ≤ ∏ j, |X x j|)
    (hf : ∀ x ∈ s, ‖f x‖ ≤ C * ∏ j, min 1 ((side (a j))^(-3/2:ℝ))) :
    ‖∑ x ∈ s, f x‖ ≤ (2^Fintype.card V+1)*C*M^(3/2-e:ℝ) * ∏ j, profile e (a j) := by
  have hp := prod_nonneg (s:=univ) (f:=fun j => profile e (a j))
    fun j _ => profile_nonneg _ _
  rcases s.eq_empty_or_nonempty with hem | hs
  · rw [hem,sum_empty,norm_zero]
    positivity
  obtain ⟨h1,h2⟩ := trace_box s X (fun j => side (a j)) v zero_lt_one hm
    (fun j => (side_pos _).le) box (by simpa using sep) (by simpa using hn)
  rw [one_mul] at h1 h2
  have h3 := rpow_le_rpow_of_exponent_le (h1 hs) (show (1:ℝ) ≤ 3/2-e by linarith)
  rw [rpow_one] at h3
  have h4 := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have h5 := prod_nonneg (s:=univ) (f:=fun j => min 1 (side (a j)^(-3/2:ℝ)))
    fun j _ => le_min zero_le_one (rpow_nonneg (side_pos _).le _)
  have h6 := prod_pos (s:=univ) (f:=fun j => side (a j)) fun j _ => side_pos _
  refine (norm_sum_le _ _).trans ((sum_le_sum hf).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h4 (mul_nonneg hc h5)).trans_eq ?_
  simp only [profile,prod_mul_distrib]
  rw [finset_prod_rpow _ (fun j => side (a j)) (fun j _ => (side_pos _).le),
    mul_rpow hm.le h6.le]
  ring

omit [DecidableEq V] in
theorem open_sum (g : (V → ℤ) → ℂ) {C e : ℝ}
    (hc : 0 ≤ C) (he : 0 < e) (he' : e < 1/2)
    (hg : ∀ a, ‖g a‖ ≤ C * ∏ j, profile e (a j)) :
    Summable (fun a => ‖g a‖) ∧
    ‖∑' a, g a‖ ≤ C * (∑' n, profile e n)^Fintype.card V := by
  have hs := ((shell_summable (V := V) he he').mul_left C)
  have h := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hg hs
  refine ⟨h,(norm_tsum_le_tsum_norm h).trans ?_⟩
  apply le_of_tendsto h.hasSum
  filter_upwards with s
  apply (sum_le_sum (fun a _ => hg a)).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (shell_bound he he' s) hc

theorem ww_scale {b m K e : ℝ} (hb : 0 < b) (hm : 0 < m) (hk : 0 < K) :
    m^e * (b*m/K^2)^(3/2-e:ℝ) = b^(3/2-e:ℝ)*K^(-3+2*e:ℝ)*m^(3/2:ℝ) := by
  rw [div_rpow (by positivity) (by positivity),mul_rpow hb.le hm.le,
    ← rpow_natCast_mul hk.le,show (-3+2*e:ℝ) = -((↑(2:ℕ):ℝ)*(3/2-e)) by push_cast; ring,
    rpow_neg hk.le,show m^(3/2:ℝ) = m^e*m^(3/2-e:ℝ) by rw [← rpow_add hm]; ring_nf]
  ring

end QuadraticTwists.Hilbert.Boxes
