import Manin.BigTight
import Mathlib.Algebra.BigOperators.Field

/-! Theorem 10.1. Pass from tightness for a finite height ball and
counts on individual fibers to a convergent, positive series. The base
may be restricted to the fibers meeting the chosen open set. -/
namespace Manin
open Filter Topology

variable {ι X Y : Type*} [DecidableEq Y] (A : ι → Finset X) (q : X → Y) (d : ι → ℝ)

noncomputable def bigFiberCount (b : ι) (y : Y) : ℝ :=
  ((A b).filter fun x => q x = y).card / d b

theorem big_count_partition (b : ι) (s : Finset Y) :
    (∑ y ∈ s, bigFiberCount A q d b y) +
      ((A b).filter fun x => q x ∉ s).card / d b = (A b).card / d b := by
  unfold bigFiberCount
  rw [← Finset.sum_div,← Nat.cast_sum,Finset.sum_card_fiberwise_eq_card_filter,
    ← add_div,← Nat.cast_add,Finset.filter_card_add_filter_neg_card_eq_card]

variable {l : Filter ι} (hd : ∀ᶠ b in l, 0 < d b)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ s : Finset Y, ∀ᶠ b in l,
      ((A b).filter fun x => q x ∉ s).card / d b ≤ ε)

include hd in
theorem big_count_subset (s : Finset Y) :
    ∀ᶠ b in l, ∑ y ∈ s, bigFiberCount A q d b y ≤ (A b).card / d b := by
  filter_upwards [hd] with b hb
  rw [← big_count_partition A q d b s]
  exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hb.le)

include ht in
theorem big_count_tight : BigTight l (bigFiberCount A q d) (fun b => (A b).card / d b) := by
  intro ε hε
  obtain ⟨s,hs⟩ := ht ε hε
  refine ⟨s,?_⟩
  filter_upwards [hs] with b hb
  rw [← big_count_partition A q d b s]
  exact add_le_add le_rfl hb

include hd ht in
theorem big_count [l.NeBot] [Nonempty Y] (c : Y → ℝ) (hp : ∀ y, 0 < c y)
    (h : ∀ y, Tendsto (fun b => bigFiberCount A q d b y) l (𝓝 (c y))) :
    Summable c ∧ 0 < ∑' y, c y ∧
      Tendsto (fun b => (A b).card / d b) l (𝓝 (∑' y, c y)) ∧
      Tendsto (fun b => (A b).card / ((∑' y, c y) * d b)) l (𝓝 1) := by
  have h0 := fun y => (hp y).le
  have ht' := big_count_tight A q d ht
  have hs := big_fiber_summable h h0 (big_count_subset A q d hd) ht'
  have hl := big_fiber_limit h h0 (big_count_subset A q d hd) ht'
  obtain ⟨y⟩ := ‹Nonempty Y›
  have hc := (hp y).trans_le (hs.le_tsum y (fun z _ => h0 z))
  refine ⟨hs,hc,hl,?_⟩
  have he := hl.div_const (∑' y, c y)
  rw [div_self hc.ne'] at he
  exact he.congr' (Eventually.of_forall fun b => (div_mul_eq_div_div_swap _ _ _).symm)

end Manin
