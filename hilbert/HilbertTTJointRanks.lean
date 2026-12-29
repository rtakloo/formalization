import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Finset.Card

/-! §27, v1 lines 6244–6250. Count distinct smaller entries in
the union of the two lists. The rank difference detects the weak
inequality in the lower half of ℤ/(2L), including ties at zero. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset
open scoped Classical

def ttJointRank (s : Finset ℝ) (x : ℝ) := (s.filter (· < x)).card

theorem tt_joint_rank_lt {s : Finset ℝ} {x : ℝ} (hx : x ∈ s) :
    ttJointRank s x < s.card := by
  apply card_lt_card
  exact ⟨filter_subset _ _,fun h => (lt_irrefl x) (mem_filter.mp (h hx)).2⟩

theorem tt_joint_rank_strict {s : Finset ℝ} {x y : ℝ} (hx : x ∈ s) (h : x < y) :
    ttJointRank s x < ttJointRank s y := by
  apply card_lt_card
  refine ⟨fun z hz => ?_,fun he =>
    (lt_irrefl x) (mem_filter.mp (he (mem_filter.mpr ⟨hx,h⟩))).2⟩
  exact mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.trans h⟩

theorem tt_joint_rank_le {s : Finset ℝ} {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    ttJointRank s x ≤ ttJointRank s y ↔ x ≤ y := by
  constructor
  · exact fun h => le_of_not_gt fun h' => not_lt.mpr h (tt_joint_rank_strict hy h')
  intro h
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  exact (tt_joint_rank_strict hx h).le

theorem tt_joint_rank_eq {s : Finset ℝ} {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    ttJointRank s x = ttJointRank s y ↔ x = y := by
  rw [le_antisymm_iff,tt_joint_rank_le hx hy,tt_joint_rank_le hy hx,le_antisymm_iff]

theorem tt_rank_mod_interval {L m n : ℕ} [NeZero (2*L)] (hm : m < L) (hn : n < L) :
    ((m : ZMod (2*L)) - n).val < L ↔ n ≤ m := by
  have ha : (m : ZMod (2*L)).val = m := ZMod.val_natCast_of_lt (by omega)
  have hb : (n : ZMod (2*L)).val = n := ZMod.val_natCast_of_lt (by omega)
  rcases le_or_gt n m with h|h
  · rw [ZMod.val_sub (hb.trans_le (h.trans_eq ha.symm)),ha,hb]
    omega
  have hne : (n : ZMod (2*L)) - m ≠ 0 := by
    intro e
    have he := congrArg ZMod.val (sub_eq_zero.mp e)
    omega
  rw [← neg_sub (n : ZMod (2*L)) m,ZMod.neg_val,if_neg hne,
    ZMod.val_sub (ha.trans_le (h.le.trans_eq hb.symm)),ha,hb]
  omega

variable {α β : Type}

def ttJointList (s : Finset α) (t : Finset β) (z : α → ℝ) (w : β → ℝ) (b : ℝ) :=
  s.image (fun x => |z x|) ∪ t.image (fun y => b * |w y|)

theorem tt_joint_list_card (s : Finset α) (t : Finset β) (z : α → ℝ) (w : β → ℝ) (b : ℝ) :
    (ttJointList s t z w b).card ≤ s.card + t.card :=
  (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

variable {L : ℕ} [NeZero (2*L)]

theorem tt_joint_rank_cut {s : Finset α} {t : Finset β} (z : α → ℝ) (w : β → ℝ) (b : ℝ)
    (hl : (ttJointList s t z w b).card ≤ L) {x : α} {y : β} (hx : x ∈ s) (hy : y ∈ t) :
    let R := ttJointList s t z w b
    ((ttJointRank R |z x| : ZMod (2*L)) - ttJointRank R (b * |w y|)).val < L ↔
      b * |w y| ≤ |z x| := by
  intro R
  have hu : |z x| ∈ R := mem_union_left _ (mem_image_of_mem _ hx)
  have hv : b * |w y| ∈ R := mem_union_right _ (mem_image_of_mem _ hy)
  exact (tt_rank_mod_interval ((tt_joint_rank_lt hu).trans_le hl)
    ((tt_joint_rank_lt hv).trans_le hl)).trans (tt_joint_rank_le hv hu)

def ttRankLeft (R : Finset ℝ) (j : ZMod (2*L)) (z : ℝ) :=
  ZMod.stdAddChar (-((ttJointRank R |z| : ZMod (2*L)) * j))

def ttRankRight (R : Finset ℝ) (b : ℝ) (j : ZMod (2*L)) (w : ℝ) :=
  ZMod.stdAddChar ((ttJointRank R (b * |w|) : ZMod (2*L)) * j)

theorem tt_rank_unit (R : Finset ℝ) (b : ℝ) (j : ZMod (2*L)) (z w : ℝ) :
    ‖ttRankLeft R j z‖ = 1 ∧ ‖ttRankRight R b j w‖ = 1 := by
  simp only [ttRankLeft,ttRankRight,ZMod.stdAddChar_apply,Circle.norm_coe,and_self]

theorem tt_rank_character (R : Finset ℝ) (b : ℝ) (j : ZMod (2*L)) (z w : ℝ) :
    ZMod.stdAddChar (-(((ttJointRank R |z| : ZMod (2*L)) - (ttJointRank R (b * |w|) : ZMod (2*L)))*j)) =
      ttRankLeft R j z * ttRankRight R b j w := by
  rw [sub_mul,sub_eq_add_neg,neg_add,neg_neg,AddChar.map_add_eq_mul]
  rfl

theorem tt_joint_rank_expansion {s : Finset α} {t : Finset β}
    (z : α → ℝ) (w : β → ℝ) (b : ℝ) (hl : (ttJointList s t z w b).card ≤ L)
    (c : ZMod (2*L) → ℂ)
    (hf : ∀ x : ZMod (2*L), (∑ j, c j * ZMod.stdAddChar (-(x*j))) =
      if x.val < L then 1 else 0)
    {x : α} {y : β} (hx : x ∈ s) (hy : y ∈ t) :
    let R := ttJointList s t z w b
    (if b * |w y| ≤ |z x| then (1:ℂ) else 0) =
      ∑ j, c j * (ttRankLeft R j (z x) * ttRankRight R b j (w y)) := by
  intro R
  have h := hf ((ttJointRank R |z x| : ZMod (2*L)) - ttJointRank R (b * |w y|))
  simp only [R,tt_joint_rank_cut z w b hl hx hy,tt_rank_character] at h
  exact h.symm

end QuadraticTwists.Hilbert.Hecke
