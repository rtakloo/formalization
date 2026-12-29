import HilbertMixedGeometric

/-! §25. Retain the lower product cutoff for later weighted boxes. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real Finset Boxes
variable {V α : Type} [Fintype V] [DecidableEq V]

theorem mixed_box_count (v : V) (s : Finset α) (X : α → V → ℝ) (a : V → ℕ)
    (f : α → ℝ) {M C e p : ℝ} (hm : 0 < M) (hc : 0 ≤ C) (hp : 1 ≤ p)
    (box : ∀ x ∈ s, ∀ j, |X x j| ≤ (2:ℝ)^a j)
    (sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1/M ≤ ∏ j, |X x j-X y j|)
    (low : ∀ x ∈ s, 1/M ≤ ∏ j, |X x j|)
    (hf : ∀ x ∈ s, f x ≤ C * ∏ j, mixedGeo (e-2) (a j)) :
    ∑ x ∈ s, f x ≤ (2^Fintype.card V+1)*C*M^p * ∏ j, mixedGeo (p+(e-2)) (a j) := by
  have hg (b : ℝ) : 0 ≤ ∏ j, mixedGeo b (a j) :=
    prod_nonneg fun _ _ => mixed_geo_nonneg _ _
  rcases s.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty]
    exact mul_nonneg (by positivity) (hg _)
  obtain ⟨h1,h2⟩ := trace_box s X (fun j => (2:ℝ)^a j) v zero_lt_one hm
    (fun _ => by positivity) box (by simpa using sep) (by simpa using low)
  rw [one_mul] at h1 h2
  have h3 := rpow_le_rpow_of_exponent_le (h1 h) hp
  rw [rpow_one] at h3
  have h4 := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  refine (sum_le_sum hf).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h4 (mul_nonneg hc (hg _))).trans_eq ?_
  have ht : 0 < ∏ j, (2:ℝ)^a j := prod_pos fun _ _ => by positivity
  have hadd (i : ℕ) : mixedGeo (p+(e-2)) i = ((2:ℝ)^i)^p * mixedGeo (e-2) i :=
    Real.rpow_add (by positivity) _ _
  simp only [hadd,prod_mul_distrib]
  rw [finset_prod_rpow _ (fun j => (2:ℝ)^a j) (fun _ _ => by positivity) p, mul_rpow hm.le ht.le]
  ring

end QuadraticTwists.Hilbert.Hecke
