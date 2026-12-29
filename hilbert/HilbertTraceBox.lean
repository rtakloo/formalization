import HilbertBoxes

/-! §24. Counting observation after the kernel normalization. The
separation constant is 1/(N(b)m). No aspect ratio is assumed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Boxes
open Finset
variable {V α : Type*} [Fintype V] [DecidableEq V]

theorem trace_box (s : Finset α) (X : α → V → ℝ) (H : V → ℝ) (v : V)
    {b m : ℝ} (hb : 0 < b) (hm : 0 < m) (hh : ∀ j, 0 ≤ H j)
    (box : ∀ x ∈ s, ∀ j, |X x j| ≤ H j)
    (sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1/(b*m) ≤ ∏ j, |X x j-X y j|)
    (hn : ∀ x ∈ s, 1/(b*m) ≤ ∏ j, |X x j|) :
    (s.Nonempty → 1 ≤ b*m*(∏ j, H j)) ∧
    (s.card:ℝ) ≤ (2^Fintype.card V+1)* (b*m*(∏ j, H j)) := by
  have h (hs : s.Nonempty) : 1 ≤ b*m*(∏ j, H j) := by
    obtain ⟨x,hx⟩ := hs
    rw [mul_comm,← div_le_iff₀ (by positivity)]
    exact (hn x hx).trans (prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => box x hx j))
  refine ⟨h,?_⟩
  rcases s.eq_empty_or_nonempty with he|hs
  · rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (prod_nonneg fun j _ => hh j))
  have hc := count s X (fun j => -H j) (fun j => 2*H j) v (by positivity : 0 < 1/(b*m))
    (fun j => mul_nonneg (by norm_num) (hh j)) (fun x hx j => by
      obtain ⟨a,c⟩ := abs_le.mp (box x hx j)
      exact ⟨a,by dsimp; linarith⟩) sep
  rw [prod_mul_distrib,prod_const,card_univ,one_div,div_inv_eq_mul] at hc
  have hp := prod_nonneg (s:=univ) (f:=H) fun j _ => hh j
  have he := Nat.floor_le (show 0 ≤ (2:ℝ)^Fintype.card V*(∏ j, H j)*(b*m) by positivity)
  have ha := Nat.cast_le (α := ℝ) |>.mpr hc
  push_cast at ha
  nlinarith only [ha,he,h hs]

end QuadraticTwists.Hilbert.Boxes
