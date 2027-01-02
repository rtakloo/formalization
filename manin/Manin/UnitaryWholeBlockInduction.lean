import Manin.UnitaryBlockEscape
import Manin.UnitaryWholeTranslate

/-! Provisional A159. arXiv:2612.37749v1, §28, lines 6535–6549, 6565–6623
and 6671–6693. Induct on dimension with the same base and the original
later-slot laws. The local pole estimate and the geometric cover by residual
problems are inputs at each step. -/

namespace Manin

open Finset Real
open scoped Classical

variable {W I P X : Type}

/-- A layer has one draw per slot. The tail law factors on every test function,
including those that count irregular blocks. Earlier slots record either a fixed
draw or an omission. The map `relative` sends a frame to its point relative to Y₀. -/
structure UnitaryWholeBlockData (W I P X : Type) where
  layers : ℕ
  layer : ℕ → UnitaryWholeTranslateLaw (I → P)
  tail : ℕ → UnitaryWholeTranslateLaw W
  join : ℕ → (I → P) → W → W
  product : ∀ l, l < layers → ∀ f : W → ℝ,
    (∑ w ∈ (tail l).records, (tail l).weight w * f w) =
      ∑ e ∈ (layer l).records, (layer l).weight e *
        ∑ w ∈ (tail (l + 1)).records, (tail (l + 1)).weight w * f (join l e w)
  base : X
  relative : X → X → X
  regular : ℕ → (ℕ → I → Option P) → W → Prop
  frames : ℕ → (ℕ → I → Option P) → W → Set X
  scale : ℕ → ℝ
  cap : ℕ → ℝ

/-- Fix the other draws of the current layer and omit the selected slot. -/
noncomputable def unitaryWholeBlockPast (past : ℕ → I → Option P) (l : ℕ) (e : I → P) (i : I) :
    ℕ → I → Option P :=
  fun k j ↦ if k = l then (if j = i then none else some (e j)) else past k j

/-- The test uses the same base at every depth and allows any permitted frame. -/
def UnitaryWholeBlockHit (b : UnitaryWholeBlockData W I P X) (l : ℕ)
    (past : ℕ → I → Option P) (V : X → Prop) (w : W) : Prop :=
  b.regular l past w ∧ ∃ y ∈ b.frames l past w, V (b.relative b.base y)

/-- One step at a fixed history and irreducible variety. The pole event and
the list of slot and component pairs are fixed before drawing the tail.
Only the pole event has a mass estimate. The residual events have a geometric
degree budget and strictly smaller dimension. -/
def UnitaryWholeBlockStep (b : UnitaryWholeBlockData W I P X) (irreducible : (X → Prop) → Prop)
    (dim degree : (X → Prop) → ℕ) (D : ℕ) (C : ℝ) : Prop :=
  ∀ l past V, l + dim V < b.layers → irreducible V → (degree V : ℝ) ≤ b.scale l →
    ∃ (pole : W → Prop) (J : Finset (I × (X → Prop))),
      unitaryWholeTranslateMass (b.tail l) pole ≤ C * b.scale l ^ (-(3 : ℝ) / 4) ∧
      (∀ j ∈ J, irreducible j.2 ∧ dim j.2 < dim V ∧ 1 ≤ degree j.2) ∧
      (∑ j ∈ J, (degree j.2 : ℝ)) ≤ b.cap l ^ D ∧
      ∀ e ∈ (b.layer l).records, ∀ w ∈ (b.tail (l + 1)).records,
        UnitaryWholeBlockHit b l past V (b.join l e w) →
        pole (b.join l e w) ∨ ∃ j ∈ J,
          UnitaryWholeBlockHit b (l + 1) (unitaryWholeBlockPast past l e j.1) j.2 w

private theorem unitary_whole_mass_cover_aux {A : Type} (law : UnitaryWholeTranslateLaw W)
    (J : Finset A) (event pole : W → Prop) (hit : A → W → Prop)
    (hcover : ∀ w ∈ law.records, event w → pole w ∨ ∃ j ∈ J, hit j w) :
    unitaryWholeTranslateMass law event ≤
      unitaryWholeTranslateMass law pole + ∑ j ∈ J, unitaryWholeTranslateMass law (hit j) := by
  unfold unitaryWholeTranslateMass
  rw [sum_comm (s := J), ← sum_add_distrib]
  refine sum_le_sum fun w hw ↦ ?_
  rw [← mul_sum, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (law.nonneg w hw)
  have hn (j) (_ : j ∈ J) : 0 ≤ (if hit j w then (1 : ℝ) else 0) := by split <;> simp
  have hp : 0 ≤ (if pole w then (1 : ℝ) else 0) := by split <;> simp
  split
  · rename_i he
    rcases hcover w hw he with h | ⟨j, hj, h⟩
    · rw [if_pos h]
      exact le_add_of_nonneg_right (sum_nonneg hn)
    · have hle := single_le_sum hn hj
      rw [if_pos h] at hle
      exact hle.trans (le_add_of_nonneg_left hp)
  · exact add_nonneg hp (sum_nonneg hn)

private theorem unitary_whole_mass_product_aux (b : UnitaryWholeBlockData W I P X)
    {l : ℕ} (hl : l < b.layers) (event : W → Prop) :
    unitaryWholeTranslateMass (b.tail l) event =
      ∑ e ∈ (b.layer l).records, (b.layer l).weight e *
        unitaryWholeTranslateMass (b.tail (l + 1)) (fun w ↦ event (b.join l e w)) :=
  b.product l hl (fun w ↦ if event w then 1 else 0)

private theorem unitary_whole_residual_cost_aux {A : Type} (J : Finset A) (degree : A → ℕ)
    {R S H sep C : ℝ} {D : ℕ} (hR : 1 ≤ R) (hH : R ≤ H) (hsep : 4 * ((D : ℝ) + 1) ≤ 3 * sep)
    (hS : H ^ sep ≤ S) (hC : 0 ≤ C) (hpos : ∀ j ∈ J, 1 ≤ degree j)
    (hdegree : (∑ j ∈ J, (degree j : ℝ)) ≤ H ^ D) (cost : A → ℝ)
    (hcost : ∀ j ∈ J, (degree j : ℝ) ≤ S → cost j ≤ C * S ^ (-(3 : ℝ) / 4)) :
    ∑ j ∈ J, cost j ≤ C * R ^ (-(3 : ℝ) / 4) := by
  have hpow : H ^ D ≤ S := by
    rw [← rpow_natCast]
    exact (rpow_le_rpow_of_exponent_le (hR.trans hH) (by linarith : (D : ℝ) ≤ sep)).trans hS
  have hcard : (J.card : ℝ) ≤ H ^ D := by
    refine le_trans ?_ hdegree
    simpa using (sum_le_sum (s := J) (f := fun _ ↦ (1 : ℝ))
      (fun j hj ↦ Nat.one_le_cast.mpr (hpos j hj)))
  have hs := (rpow_pos_of_pos (zero_lt_one.trans_le (hR.trans hH)) sep).trans_le hS
  calc
    _ ≤ ∑ _j ∈ J, C * S ^ (-(3 : ℝ) / 4) := by
      refine sum_le_sum fun j hj ↦ hcost j hj ?_
      exact (single_le_sum (f := fun i ↦ (degree i : ℝ))
        (fun i _ ↦ Nat.cast_nonneg (degree i)) hj).trans (hdegree.trans hpow)
    _ ≤ C * H ^ D * S ^ (-(3 : ℝ) / 4) := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm (J.card : ℝ) C]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hC) (by positivity)
    _ ≤ C / R := unitary_whole_translate_cost hR hH hsep hS hC
    _ ≤ C * R ^ (-(3 : ℝ) / 4) := by
      rw [div_eq_mul_inv, ← rpow_neg_one]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hR (by norm_num)) hC

variable (b : UnitaryWholeBlockData W I P X) {irreducible : (X → Prop) → Prop}
  {dim degree : (X → Prop) → ℕ} {D : ℕ} {C sep : ℝ}

/-- Strong induction on dimension, with at least one more remaining layer
than the dimension. A zero-dimensional problem has no residual components. -/
theorem unitary_whole_block_irreducible (hC : 0 ≤ C) (hsep : 4 * ((D : ℝ) + 1) ≤ 3 * sep)
    (hscale : ∀ l, l < b.layers → 1 ≤ b.scale l ∧ b.scale l ≤ b.cap l ∧
      b.cap l ^ sep ≤ b.scale (l + 1))
    (hstep : UnitaryWholeBlockStep b irreducible dim degree D C) (d : ℕ) :
    ∀ l past V, dim V = d → l + d < b.layers → irreducible V → (degree V : ℝ) ≤ b.scale l →
      unitaryWholeTranslateMass (b.tail l) (UnitaryWholeBlockHit b l past V) ≤
        ((d : ℝ) + 1) * C * b.scale l ^ (-(3 : ℝ) / 4) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro l past V hd hl hV hdeg
    have hl' : l < b.layers := by omega
    obtain ⟨hr, hh, hs⟩ := hscale l hl'
    obtain ⟨pole, J, hpole, hdim, hdegree, hcover⟩ := hstep l past V (by omega) hV hdeg
    let child := fun (e : I → P) (j : I × (X → Prop)) ↦
      UnitaryWholeBlockHit b (l + 1) (unitaryWholeBlockPast past l e j.1) j.2
    rw [unitary_whole_mass_product_aux b hl']
    have hlocal (e) (he : e ∈ (b.layer l).records) :
        unitaryWholeTranslateMass (b.tail (l + 1))
          (fun w ↦ UnitaryWholeBlockHit b l past V (b.join l e w)) ≤
        unitaryWholeTranslateMass (b.tail (l + 1)) (fun w ↦ pole (b.join l e w)) +
          (d : ℝ) * C * b.scale l ^ (-(3 : ℝ) / 4) := by
      refine (unitary_whole_mass_cover_aux _ J _ _ (child e) (hcover e he)).trans
        (add_le_add le_rfl ?_)
      refine unitary_whole_residual_cost_aux J (fun j ↦ degree j.2) hr hh hsep hs
        (by positivity) (fun j hj ↦ (hdim j hj).2.2) hdegree _ ?_
      intro j hj hjdeg
      obtain ⟨hirr, hlt, _⟩ := hdim j hj
      have hlt' : dim j.2 < d := by omega
      refine (ih _ hlt' (l + 1) _ _ rfl (by omega) hirr hjdeg).trans ?_
      have hle : (dim j.2 : ℝ) + 1 ≤ d := by exact_mod_cast hlt'
      have hpos := (rpow_pos_of_pos (zero_lt_one.trans_le (hr.trans hh)) sep).trans_le hs
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hC) (by positivity)
    refine (sum_le_sum fun e he ↦
      mul_le_mul_of_nonneg_left (hlocal e he) ((b.layer l).nonneg e he)).trans ?_
    rw [unitary_whole_mass_product_aux b hl'] at hpole
    simp only [mul_add, sum_add_distrib, ← sum_mul, (b.layer l).total, one_mul]
    exact (add_le_add hpole le_rfl).trans_eq (by ring)

/-- A proper section is covered by irreducible components of dimension below
the ambient dimension, with total degree charged to the original section. -/
def UnitaryWholeBlockDecomposition (proper irreducible : (X → Prop) → Prop)
    (dim degree : (X → Prop) → ℕ) (n : ℕ) : Prop :=
  ∀ V, proper V → ∃ J : Finset (X → Prop),
    (∀ U ∈ J, irreducible U ∧ dim U < n ∧ 1 ≤ degree U) ∧
    (∑ U ∈ J, (degree U : ℝ)) ≤ degree V ∧ ∀ x, V x → ∃ U ∈ J, U x

private theorem unitary_whole_mass_union_aux {A : Type} (law : UnitaryWholeTranslateLaw W)
    (J : Finset A) (event : W → Prop) (hit : A → W → Prop)
    (hcover : ∀ w ∈ law.records, event w → ∃ j ∈ J, hit j w) :
    unitaryWholeTranslateMass law event ≤ ∑ j ∈ J, unitaryWholeTranslateMass law (hit j) := by
  simpa [unitaryWholeTranslateMass] using
    unitary_whole_mass_cover_aux law J event (fun _ ↦ False) hit
      (fun w hw he ↦ Or.inr (hcover w hw he))

private theorem unitary_whole_section_cost_aux (hC : 0 ≤ C) {V : X → Prop}
    (hR : 1 ≤ b.scale 0) (hdeg : (degree V : ℝ) ≤ b.scale 0)
    (J : Finset (X → Prop))
    (hJ : ∀ U ∈ J, irreducible U ∧ dim U < b.layers ∧ 1 ≤ degree U)
    (hdegree : (∑ U ∈ J, (degree U : ℝ)) ≤ degree V)
    (hcover : ∀ x, V x → ∃ U ∈ J, U x)
    (hbound : ∀ U, dim U < b.layers → irreducible U → (degree U : ℝ) ≤ b.scale 0 →
      unitaryWholeTranslateMass (b.tail 0) (UnitaryWholeBlockHit b 0 (fun _ _ ↦ none) U) ≤
        ((dim U : ℝ) + 1) * C * b.scale 0 ^ (-(3 : ℝ) / 4)) :
    unitaryWholeTranslateMass (b.tail 0) (UnitaryWholeBlockHit b 0 (fun _ _ ↦ none) V) ≤
      degree V * ((b.layers : ℝ) * C * b.scale 0 ^ (-(3 : ℝ) / 4)) := by
  let hit := fun U ↦ UnitaryWholeBlockHit b 0 (fun _ _ ↦ none) U
  have hcard : (J.card : ℝ) ≤ degree V := by
    refine le_trans ?_ hdegree
    simpa using (sum_le_sum (s := J) (f := fun _ ↦ (1 : ℝ))
      (fun U hU ↦ Nat.one_le_cast.mpr (hJ U hU).2.2))
  have hcover' (w) (_ : w ∈ (b.tail 0).records) (hw : hit V w) : ∃ U ∈ J, hit U w := by
    obtain ⟨hr, y, hy, hv⟩ := hw
    obtain ⟨U, hU, hu⟩ := hcover _ hv
    exact ⟨U, hU, hr, y, hy, hu⟩
  refine (unitary_whole_mass_union_aux (b.tail 0) J (hit V) hit hcover').trans ?_
  calc
    _ ≤ ∑ _U ∈ J, (b.layers : ℝ) * C * b.scale 0 ^ (-(3 : ℝ) / 4) := by
      refine sum_le_sum fun U hU ↦ ?_
      obtain ⟨hi, hd, _⟩ := hJ U hU
      have hle := single_le_sum (f := fun U ↦ (degree U : ℝ))
        (fun U _ ↦ Nat.cast_nonneg (degree U)) hU
      refine (hbound U hd hi (hle.trans (hdegree.trans hdeg))).trans ?_
      have hdim : (dim U : ℝ) + 1 ≤ b.layers := by exact_mod_cast hd
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdim hC)
        (rpow_nonneg (zero_le_one.trans hR) _)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard
        (mul_nonneg (by positivity) (rpow_nonneg (zero_le_one.trans hR) _))

/-- Sum the component estimates over a fixed family. The quarter-power
degree budget leaves the half-power saving on the original block law. -/
theorem unitary_whole_block_of_steps {proper : (X → Prop) → Prop} {budget : ℝ}
    (hC : 0 ≤ C) (hsep : 4 * ((D : ℝ) + 1) ≤ 3 * sep)
    (hscale : ∀ l, l < b.layers → 1 ≤ b.scale l ∧ b.scale l ≤ b.cap l ∧
      b.cap l ^ sep ≤ b.scale (l + 1))
    (hR : 1 ≤ b.scale 0) (hbudget : budget ≤ b.scale 0 ^ (1 / 4 : ℝ))
    (hstep : UnitaryWholeBlockStep b irreducible dim degree D C)
    (hdecomp : UnitaryWholeBlockDecomposition proper irreducible dim degree b.layers) :
    UnitaryWholeBlock (b.tail 0).records (b.tail 0).weight (b.regular 0 (fun _ _ ↦ none))
      (fun w ↦ b.relative b.base '' b.frames 0 (fun _ _ ↦ none) w)
      proper degree budget (b.layers * C) (b.scale 0) := by
  intro A _ V hproper hdegree
  let hit := fun a ↦ UnitaryWholeBlockHit b 0 (fun _ _ ↦ none) (V a)
  let bad := fun w ↦ b.regular 0 (fun _ _ ↦ none) w ∧
    ∃ x ∈ b.relative b.base '' b.frames 0 (fun _ _ ↦ none) w, ∃ a, V a x
  have hcover (w) (_ : w ∈ (b.tail 0).records) (hw : bad w) : ∃ a ∈ univ, hit a w := by
    obtain ⟨hr, _, ⟨y, hy, rfl⟩, a, ha⟩ := hw
    exact ⟨a, mem_univ _, hr, y, hy, ha⟩
  have hpow := rpow_le_rpow_of_exponent_le hR (by norm_num : (1 / 4 : ℝ) ≤ 1)
  rw [rpow_one] at hpow
  have hmass : (∑ w ∈ (b.tail 0).records, (b.tail 0).weight w *
      unitaryBlockSection (b.regular 0 (fun _ _ ↦ none) w)
        (b.relative b.base '' b.frames 0 (fun _ _ ↦ none) w) V) =
      unitaryWholeTranslateMass (b.tail 0) bad := by
    unfold unitaryWholeTranslateMass
    refine sum_congr rfl fun w _ ↦ ?_
    unfold unitaryBlockSection bad
    split <;> rename_i hw <;> simp [hw]
  rw [hmass]
  refine (unitary_whole_mass_union_aux (b.tail 0) univ bad hit hcover).trans ?_
  calc
    _ ≤ ∑ a, degree (V a) * ((b.layers : ℝ) * C * b.scale 0 ^ (-(3 : ℝ) / 4)) := by
      refine sum_le_sum fun a ha ↦ ?_
      obtain ⟨J, hJ, hdeg, hmeet⟩ := hdecomp (V a) (hproper a)
      have hle := single_le_sum (f := fun a ↦ (degree (V a) : ℝ))
        (fun a _ ↦ Nat.cast_nonneg (degree (V a))) ha
      refine unitary_whole_section_cost_aux b hC hR
        (hle.trans (hdegree.trans (hbudget.trans hpow))) J hJ hdeg hmeet ?_
      exact fun U hd ↦ unitary_whole_block_irreducible b hC hsep hscale hstep (dim U)
        0 _ U rfl (by simpa using hd)
    _ ≤ b.scale 0 ^ (1 / 4 : ℝ) * ((b.layers : ℝ) * C * b.scale 0 ^ (-(3 : ℝ) / 4)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hdegree.trans hbudget)
        (mul_nonneg (by positivity) (rpow_nonneg (zero_le_one.trans hR) _))
    _ = _ := by
      rw [mul_left_comm, ← rpow_add (zero_lt_one.trans_le hR),
        show (1 / 4 : ℝ) + -(3 : ℝ) / 4 = -(1 : ℝ) / 2 by norm_num]

end Manin
