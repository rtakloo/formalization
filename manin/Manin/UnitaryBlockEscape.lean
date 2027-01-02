import Manin.UnitaryNormHits
import Manin.UnitaryContactWeight

/-! Provisional A143. arXiv:2612.37749v1, §28, lines 6571–6588 and
6697–6740, and §32, lines 7380–7394 and 7447–7465.
The sections are fixed before the current block and the last prime.
The geometric comparisons and the internal whole-block theorem are inputs. -/

namespace Manin

open Filter Real
open scoped Classical

variable {W A X : Type}

/-- The supremum over records and permitted frames of one regular block,
with zero included even when there are no permitted pairs. -/
noncomputable def unitaryBlockSup (regular : Prop) (frames : Set X) (f : A → X → ℝ) : ℝ :=
  sSup {r | r = 0 ∨ regular ∧ ∃ x ∈ frames, ∃ a, r = f a x}

/-- The original block law, including its mass on irregular blocks. -/
noncomputable def unitaryBlockAverage (blocks : Finset W) (ω : W → ℝ) (regular : W → Prop)
    (frames : W → Set X) (f : A → X → ℝ) : ℝ :=
  ∑ w ∈ blocks, ω w * unitaryBlockSup (regular w) (frames w) f

/-- A regular block is counted once if any permitted frame meets the family. -/
noncomputable def unitaryBlockSection (regular : Prop) (frames : Set X) (V : A → X → Prop) : ℝ :=
  if regular ∧ ∃ x ∈ frames, ∃ a, V a x then 1 else 0

/-- Open internal input from §28, Theorem `thm:whole`, at one scale.
The predicate `proper` means proper closed, `degree` counts all geometric
components in every dimension, and `D` is the permitted subpower degree
budget. The family is fixed for the whole sum over the current block. -/
def UnitaryWholeBlock (blocks : Finset W) (ω : W → ℝ) (regular : W → Prop)
    (frames : W → Set X) (proper : (X → Prop) → Prop) (degree : (X → Prop) → ℕ)
    (D C₁ R₁ : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] (V : A → X → Prop), (∀ a, proper (V a)) →
    (∑ a, (degree (V a) : ℝ)) ≤ D →
    ∑ w ∈ blocks, ω w * unitaryBlockSection (regular w) (frames w) V ≤
      C₁ * R₁ ^ (-(1 : ℝ) / 2)

theorem unitary_block_sup_zero {regular : Prop} {frames : Set X} (f : A → X → ℝ)
    (h : ¬regular ∨ frames = ∅) : unitaryBlockSup regular frames f = 0 := by
  rcases h with h | rfl
  · simp [unitaryBlockSup, h, csSup_singleton]
  · simp [unitaryBlockSup, csSup_singleton]

private theorem block_sup_le {regular : Prop} {frames : Set X} {f : A → X → ℝ}
    {b : ℝ} (hb : 0 ≤ b) (h : regular → ∀ x ∈ frames, ∀ a, f a x ≤ b) :
    unitaryBlockSup regular frames f ≤ b := by
  unfold unitaryBlockSup
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro _ (rfl | ⟨hr, x, hx, a, rfl⟩)
  · exact hb
  · exact h hr x hx a

private theorem hit_fraction_le_one {H T : Finset ℕ} (h : H ⊆ T) :
    (H.card : ℝ) / T.card ≤ 1 := by
  by_cases ht : T.card = 0
  · simp [ht]
  exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht))).mpr
    (Nat.cast_le.mpr (Finset.card_le_card h))

/-- For any fixed family, use the small hit bound away from its union and
the trivial bound on the entire exceptional block. -/
theorem unitary_block_hit_bound {regular : Prop} {frames : Set X} {T : Finset ℕ}
    (hits : A → X → Finset ℕ) (V : A → X → Prop) {ε : ℝ} (hε : 0 ≤ ε)
    (hsub : regular → ∀ x ∈ frames, ∀ a, hits a x ⊆ T)
    (havoid : regular → ∀ x ∈ frames, ∀ a, ¬V a x → ((hits a x).card : ℝ) / T.card < ε) :
    unitaryBlockSup regular frames (fun a x ↦ ((hits a x).card : ℝ) / T.card) ≤
      ε + unitaryBlockSection regular frames V := by
  unfold unitaryBlockSection
  split
  · exact block_sup_le (add_nonneg hε zero_le_one) fun hr x hx a ↦
      (hit_fraction_le_one (hsub hr x hx a)).trans (le_add_of_nonneg_left hε)
  · rename_i h
    rw [add_zero]
    exact block_sup_le hε fun hr x hx a ↦
      (havoid hr x hx a fun hv ↦ h ⟨hr, x, hx, a, hv⟩).le

/-- The cap on the last prime is applied on the full set `T` before
passing to the supremum. The comparison holds for any normalized law
with this cap, and only the cap and nonnegativity of `K` are needed. -/
theorem unitary_block_prime_compare {blocks : Finset W} {ω : W → ℝ} {regular : W → Prop}
    {frames : W → Set X} {T : Finset ℕ} (hits : A → X → Finset ℕ)
    (hω : ∀ w ∈ blocks, 0 ≤ ω w)
    (hsub : ∀ w ∈ blocks, regular w → ∀ x ∈ frames w, ∀ a, hits a x ⊆ T)
    {K : ℝ} (hK : 0 ≤ K) {ξ : ℕ → ℝ} (hcap : ∀ p ∈ T, ξ p ≤ K / (T.card : ℝ)) :
    unitaryBlockAverage blocks ω regular frames (fun a x ↦ ∑ p ∈ hits a x, ξ p) ≤
      K * unitaryBlockAverage blocks ω regular frames
        (fun a x ↦ ((hits a x).card : ℝ) / T.card) := by
  unfold unitaryBlockAverage
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw ↦ ?_
  rw [mul_left_comm K]
  apply mul_le_mul_of_nonneg_left _ (hω w hw)
  let f (a : A) (x : X) : ℝ := ((hits a x).card : ℝ) / T.card
  let S : Set ℝ := {r | r = 0 ∨ regular w ∧ ∃ x ∈ frames w, ∃ a, r = f a x}
  have hb : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro _ (rfl | ⟨hr, x, hx, a, rfl⟩)
    · exact zero_le_one
    · exact hit_fraction_le_one (hsub w hw hr x hx a)
  have hzero : 0 ≤ sSup S := le_csSup hb (Or.inl rfl)
  refine block_sup_le (mul_nonneg hK hzero) fun hr x hx a ↦ ?_
  calc
    _ ≤ ∑ _p ∈ hits a x, K / (T.card : ℝ) :=
      Finset.sum_le_sum fun p hp ↦ hcap p (hsub w hw hr x hx a hp)
    _ = K * f a x := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_comm _ K, mul_div_assoc]
    _ ≤ K * sSup S := mul_le_mul_of_nonneg_left
      (le_csSup hb (Or.inr ⟨hr, x, hx, a, rfl⟩)) hK

/-- The reciprocal contact weights of A49 give the factor two on the
original eligible set, with the same denominator for every hit subset. -/
theorem unitary_block_contact_escape {blocks : Finset W} {ω : W → ℝ} {regular : W → Prop}
    {frames : W → Set X} {T : Finset ℕ} {c Q b : ℝ} (hits : A → X → Finset ℕ)
    (hω : ∀ w ∈ blocks, 0 ≤ ω w)
    (hsub : ∀ w ∈ blocks, regular w → ∀ x ∈ frames w, ∀ a, hits a x ⊆ T)
    (hT : UnitaryContactBounds T c Q)
    (hb : unitaryBlockAverage blocks ω regular frames
      (fun a x ↦ ((hits a x).card : ℝ) / T.card) ≤ b) :
    unitaryBlockAverage blocks ω regular frames
      (fun a x ↦ ∑ p ∈ hits a x, unitaryContactWeight T p) ≤ 2 * b :=
  (unitary_block_prime_compare hits hω hsub zero_le_two
    (fun p _ ↦ (hT.2.2.2.2.2 p).2)).trans (mul_le_mul_of_nonneg_left hb zero_le_two)

/-- A common choice for the finite record family, made before any block,
frame or prime is drawn. The properness and total degree comparisons are
required for the admissible coefficient vectors. Clearing, norm and
divisibility inputs need only hold on the permitted regular frames.
The last-prime estimate uses the same block law and the same sections. -/
theorem unitary_block_escape {a d c C : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ {Q : ℝ} {T : Finset ℕ}, 1 < Q →
      (∀ p ∈ T, p.Prime ∧ Q ≤ (p : ℝ) ∧ (p : ℝ) < 2 * Q) →
      c * L ^ (-(1 : ℝ) / 4) * (Q / log Q) ≤ (T.card : ℝ) →
      ∀ {W A X ι G R : Type} [Fintype A] [Fintype ι] [AddCommGroup G] [Fintype G] [Zero R]
        (blocks : Finset W) (ω : W → ℝ) (regular : W → Prop) (frames : W → Set X)
        (E : A → (ι → ℤ) →+ G) (value : A → (ι → ℤ) → X → R) (norm : R → ℤ)
        (sectionOf : A → (ι → ℤ) → X → Prop) (hits : A → X → Finset ℕ)
        (proper : (X → Prop) → Prop) (degree : (X → Prop) → ℕ) {m n : ℕ} {D C₁ R₁ : ℝ},
        (∀ w ∈ blocks, 0 ≤ ω w) → (∑ w ∈ blocks, ω w) = 1 →
        UnitaryWholeBlock blocks ω regular frames proper degree D C₁ R₁ →
        a * Q ^ (n + 1) / L ^ (2 * n + 1) ≤ log ((m + 1 : ℕ) : ℝ) * Fintype.card ι →
        log (Fintype.card G : ℝ) ≤ d * Q ^ (n + 1) / L ^ (2 * n + 4) →
        (∀ y, norm y = 0 → y = 0) →
        (∀ r z x, value r z x = 0 → sectionOf r z x) →
        (∀ w ∈ blocks, regular w → ∀ x ∈ frames w, ∀ r, hits r x ⊆ T) →
        (∀ z : A → ι → ℤ, (∀ r, z r ≠ 0 ∧ (∀ i, |z r i| ≤ (m : ℤ)) ∧ E r (z r) = 0) →
          (∀ r, proper (sectionOf r (z r))) ∧
          (∑ r, (degree (sectionOf r (z r)) : ℝ)) ≤ D) →
        (∀ r z, z ≠ 0 → (∀ i, |z i| ≤ (m : ℤ)) → E r z = 0 →
          ∀ w ∈ blocks, regular w → ∀ x ∈ frames w,
            (∀ p ∈ hits r x, (p : ℤ) ∣ norm (value r z x)) ∧
            (norm (value r z x) ≠ 0 → log |(norm (value r z x) : ℝ)| ≤ C * (Q / L))) →
        ∃ z : A → ι → ℤ, (∀ r, z r ≠ 0 ∧ (∀ i, |z r i| ≤ (m : ℤ)) ∧ E r (z r) = 0) ∧
          (∀ w ∈ blocks, unitaryBlockSup (regular w) (frames w)
            (fun r x ↦ ((hits r x).card : ℝ) / T.card) ≤ L ^ (-(1 : ℝ) / 2) +
              unitaryBlockSection (regular w) (frames w) (fun r ↦ sectionOf r (z r))) ∧
          unitaryBlockAverage blocks ω regular frames
            (fun r x ↦ ((hits r x).card : ℝ) / T.card) ≤
              L ^ (-(1 : ℝ) / 2) + C₁ * R₁ ^ (-(1 : ℝ) / 2) ∧
          ∀ {K : ℝ}, 0 ≤ K → ∀ ξ : ℕ → ℝ, (∀ p ∈ T, 0 ≤ ξ p) →
            (∑ p ∈ T, ξ p) = 1 → (∀ p ∈ T, ξ p ≤ K / (T.card : ℝ)) →
            unitaryBlockAverage blocks ω regular frames (fun r x ↦ ∑ p ∈ hits r x, ξ p) ≤
              K * (L ^ (-(1 : ℝ) / 2) + C₁ * R₁ ^ (-(1 : ℝ) / 2)) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), unitary_norm_hit_section (d := d) (C := C) ha hc]
    with L hL hchoose
  intro Q T hQ hT hcount W A X ι G R _ _ _ _ _ blocks ω regular frames E value norm
    sectionOf hits proper degree m n D C₁ R₁ hω hmass hwhole hbox hlist hzero hsection
    hsub hfamily hgeom
  choose z hz hb he havoid using fun r ↦ hchoose hQ hT hcount (E r) (value r) norm
    (sectionOf r) (hits r) hbox hlist hzero (hsection r)
  have hcoeff (r : A) := And.intro (hz r) (And.intro (hb r) (he r))
  let V := fun r ↦ sectionOf r (z r)
  obtain ⟨hproper, hdegree⟩ := hfamily z hcoeff
  have hblock (w : W) (hw : w ∈ blocks) :=
    unitary_block_hit_bound hits V (rpow_nonneg hL.le (-(1 : ℝ) / 2)) (hsub w hw)
      (fun hr x hx r ↦
        let hg := hgeom r (z r) (hz r) (hb r) (he r) w hw hr x hx
        havoid r x (hsub w hw hr x hx r) hg.1 hg.2)
  have havg : unitaryBlockAverage blocks ω regular frames
      (fun r x ↦ ((hits r x).card : ℝ) / T.card) ≤
        L ^ (-(1 : ℝ) / 2) + C₁ * R₁ ^ (-(1 : ℝ) / 2) := by
    unfold unitaryBlockAverage
    refine (Finset.sum_le_sum fun w hw ↦
      mul_le_mul_of_nonneg_left (hblock w hw) (hω w hw)).trans ?_
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hmass, one_mul]
    exact add_le_add_left (hwhole V hproper hdegree) _
  refine ⟨z, hcoeff, hblock, havg, ?_⟩
  intro K hK ξ _ _ hcap
  exact (unitary_block_prime_compare hits hω hsub hK hcap).trans
    (mul_le_mul_of_nonneg_left havg hK)

end Manin
