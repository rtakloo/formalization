import QuadraticTwists.CandidateSum

/-! # Assembling dyadic pieces at a candidate tuple in Lemma 6.1
A retained box either supplies the local Fourier data or has a vanishing
stationary weight and an explicit small integral. The proof includes
an empty family of active boxes. -/
noncomputable section
namespace QuadraticTwists.CandidateBoxes
open Arithmetic Arithmetic.Sieve Real Finset
open SaddleSum (Triple Piece Boxes allowance unitCost principalTerm weights)

variable {α : Type*}

/-- Enumerate a finite sum, including the case of no active terms. -/
theorem enumerate (s : Finset α) (f : α → ℂ) :
    (∑ i : Fin s.card, f (s.equivFin.symm i)) = ∑ b ∈ s, f b :=
  (Fintype.sum_equiv s.equivFin.symm _ (fun a : s => f a) (fun _ => rfl)).trans
    (Finset.sum_coe_sort s f)

theorem omitted {s a : Finset α} (h : a ⊆ s) (f : α → ℂ) {A : ℝ} (ha : 0 ≤ A)
    (hf : ∀ b ∈ s, b ∉ a → ‖f b‖ ≤ A/(1+s.card)) :
    ‖(∑ b ∈ s, f b) - ∑ b ∈ a, f b‖ ≤ A := by
  classical
  rw [← sum_sdiff_eq_sub h]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (A/(1+s.card)) (fun b hb =>
    hf b (mem_sdiff.mp hb).1 (mem_sdiff.mp hb).2)).trans ?_
  rw [nsmul_eq_mul]
  have hc : ((s \ a).card:ℝ) ≤ 1+s.card :=
    (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans (by linarith)
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ A/(1+s.card))).trans_eq
    (mul_div_cancel₀ _ (by positivity))

/-- The inactive alternative assigns no stationary mass and pays a share
of the error in `Boxes.outside`. -/
def Local (B k : ℝ) (Q Z : ℕ) (t : Triple) (n : ℕ) (I w : ℂ) : Prop :=
  (∃ p : Piece B k (k-1) Q Z t, p.value = I ∧ p.w = w) ∨
    (w = 0 ∧ ‖I‖ ≤ allowance k (unitCost B) Q Z t / (1+n))

theorem assemble {B H k : ℝ} {Q Z : ℕ} {t : Triple} (s : Finset α) (f w : α → ℂ)
    (W : ℂ) (hc : (s.card:ℝ) ≤ H*(1+log k)^2)
    (h : ∀ b ∈ s, Local B k Q Z t s.card (f b) (w b))
    (hp : ‖principalTerm (k-1) Q Z t (W - ∑ b ∈ s, w b)‖ ≤
      allowance k (unitCost B) Q Z t) :
    Nonempty (Boxes B H k (k-1) Q Z t (∑ b ∈ s, f b) W) := by
  classical
  let P := fun b => ∃ p : Piece B k (k-1) Q Z t, p.value = f b ∧ p.w = w b
  let a := s.filter P
  have hs : a ⊆ s := filter_subset _ _
  have hg (b : a) : P b := (mem_filter.mp b.property).2
  let d := fun i : Fin a.card => (hg (a.equivFin.symm i)).choose
  have hi (b : α) (hb : b ∈ s) (hn : b ∉ a) :
      w b = 0 ∧ ‖f b‖ ≤ allowance k (unitCost B) Q Z t / (1+s.card) :=
    (h b hb).resolve_left (fun hx => hn (mem_filter.mpr ⟨hb,hx⟩))
  refine ⟨⟨a.card,d,(Nat.cast_le.mpr (card_le_card hs)).trans hc,?_,?_⟩⟩
  · have he : ∑ i, (d i).value = ∑ b ∈ a, f b :=
      (sum_congr rfl (fun i _ => (hg (a.equivFin.symm i)).choose_spec.1)).trans
        (enumerate a f)
    rw [he]
    exact omitted hs f ((norm_nonneg _).trans hp) fun b hb hn => (hi b hb hn).2
  · have he : ∑ i, (d i).w = ∑ b ∈ s, w b :=
      (sum_congr rfl (fun i _ => (hg (a.equivFin.symm i)).choose_spec.2)).trans
        ((enumerate a w).trans (sum_subset hs fun b hb hn => (hi b hb hn).1))
    rw [he]
    exact hp

/-- Specialization to the actual transformed dyadic integrals. -/
theorem build (J L : Instance) (Q u v : ℕ) (ξ : ℝ) (t : Triple) (w : ℤ × ℤ → ℂ)
    {B H : ℝ} (hh : CandidateSum.bound ≤ H)
    (h : ∀ b ∈ CandidateSum.boxes J Q v ξ t,
      Local B (K J) Q (Q^2*v) t (CandidateSum.boxes J Q v ξ t).card
        (CandidateSum.piece J L Q u v t b) (w b))
    (hp : ‖principalTerm (K J-1) Q (Q^2*v) t
        (weights J L (K J-1) u Q (Q^2*v) t - ∑ b ∈ CandidateSum.boxes J Q v ξ t, w b)‖ ≤
      allowance (K J) (unitCost B) Q (Q^2*v) t) :
    Nonempty (Boxes B H (K J) (K J-1) Q (Q^2*v) t
      (CandidateSum.integral J L Q u v ξ t) (weights J L (K J-1) u Q (Q^2*v) t)) :=
  assemble _ _ _ _ ((CandidateSum.count J Q v ξ t).trans
    (mul_le_mul_of_nonneg_right hh (sq_nonneg _))) h hp

end QuadraticTwists.CandidateBoxes

namespace QuadraticTwists.CandidateBoxes
open Arithmetic Arithmetic.Sieve Real Finset SaddleSum

/-- Both factors of the stationary product are at most Z. -/
theorem factor_le {t : Triple} {Z : ℕ} (ht : Candidate Z t) : SaddleSum.factor Z t ≤ √(Z:ℝ) := by
  have hx : (x t:ℝ) ≤ Z := by exact_mod_cast ht.2.2.1.le
  have hy : (y Z t:ℝ) ≤ Z := by exact_mod_cast Nat.sub_le Z (x t)
  unfold SaddleSum.factor
  refine (Real.rpow_le_rpow (by positivity) (mul_le_mul hx hy (by positivity)
    (by positivity)) (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq ?_
  rw [← sq,← Real.rpow_natCast_mul (Nat.cast_nonneg _),Real.sqrt_eq_rpow]
  norm_num

theorem allowance_lower {t : Triple} {Q Z : ℕ} {k U : ℝ} (hk : 1 ≤ k)
    (hu : 0 ≤ U) (hq : 0 < Q) (ht : Candidate Z t) :
    U/k^2 ≤ allowance k U Q Z t := by
  have pk := zero_lt_one.trans_le hk
  have hZ : 0 < (Z:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt ht.2.2.1
  have hd := factor_pos ht
  have hp : 1 ≤ (t.1:ℝ)*Q := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast ht.1) (by exact_mod_cast hq)
  have hs : √k ≤ k := Real.sqrt_le_iff.mpr ⟨pk.le,by nlinarith⟩
  calc
    _ = U/(k*√(Z:ℝ)) * (√(Z:ℝ)/k) := by field_simp; ring
    _ ≤ allowance k U Q Z t :=
      mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) (le_mul_of_one_le_right hu hp)
        (by positivity) (mul_le_mul hs (factor_le ht) hd.le pk.le))
        (by positivity)

/-- A uniform fifth-power saving suffices to pay the entire local error
budget of each inactive box, even using a polynomial bound on the count. -/
theorem inactive {B C : ℝ} (hB : 0 < B) (hc : 0 ≤ C) (J : Instance) {Q v : ℕ}
    (ξ : ℝ) {t : Triple} (ht : Candidate (Q^2*v) t)
    (hk : C*(1+CandidateSum.bound)/unitCost B ≤ K J)
    {I w : ℂ} (hw : w = 0) (hi : ‖I‖ ≤ C*K J^(-(5:ℝ))) :
    Local B (K J) Q (Q^2*v) t (CandidateSum.boxes J Q v ξ t).card I w := by
  have hU : 0 < unitCost B := by
    have hb := boxConst_pos hB
    unfold unitCost
    positivity
  have hq : 0 < Q := by
    by_contra! h
    have hz := ht.2.2.1
    simp [Nat.eq_zero_of_le_zero h] at hz
  have hk' := (weight_gt J).le
  have pk := zero_lt_one.trans_le hk'
  have hn : 1+((CandidateSum.boxes J Q v ξ t).card:ℝ) ≤ (1+CandidateSum.bound)*(K J)^2 := by
    rw [add_mul,one_mul]
    refine add_le_add (one_le_pow₀ hk') ((CandidateSum.count J Q v ξ t).trans ?_)
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [log_nonneg hk'])
      (by linarith [Real.log_le_sub_one_of_pos pk]) 2) CandidateSum.bound_pos.le
  refine Or.inr ⟨hw, hi.trans ?_⟩
  rw [le_div_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ C*K J^(-(5:ℝ))))
  refine le_trans ?_ (allowance_lower hk' hU.le hq ht)
  rw [div_le_iff₀ hU] at hk
  have he : K J^(-(5:ℝ)) = ((K J)^5)⁻¹ := by
    rw [Real.rpow_neg pk.le,show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  rw [he]
  calc
    _ = C*(1+CandidateSum.bound)/(K J)^3 := by field_simp; ring
    _ ≤ K J*unitCost B/(K J)^3 := div_le_div_of_nonneg_right hk (by positivity)
    _ = unitCost B/(K J)^2 := by field_simp; ring

end QuadraticTwists.CandidateBoxes
