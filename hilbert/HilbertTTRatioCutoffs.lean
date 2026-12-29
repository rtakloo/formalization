import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Sort

/-! §27, v1 lines 6241–6244. The weak cutoff at the least ratio is
constant on the occupied set. Coincident ratios use a single threshold.
The cost is the initial norm plus the discrete total variation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset
open scoped Classical

theorem tt_ratio_telescope (f : ℝ → ℂ) (r : ℕ → ℝ) (hr : Monotone r)
    (n j : ℕ) (hj : j ≤ n) :
    f (r j) = f (r 0) + ∑ i ∈ range n,
      if r (i+1) ≤ r j then f (r (i+1)) - f (r i) else 0 := by
  have hs : (∑ i ∈ range j, (f (r (i+1)) - f (r i))) =
      ∑ i ∈ range n, if r (i+1) ≤ r j then f (r (i+1)) - f (r i) else 0 := by
    refine Eq.trans (sum_congr (s₁:=range j) (s₂:=range j) rfl
      (g:=fun i => if r (i+1) ≤ r j then f (r (i+1)) - f (r i) else 0)
      (fun i hi => (if_pos (hr (mem_range.mp hi : i+1 ≤ j))).symm)) ?_
    refine sum_subset (range_mono hj) ?_
    intro i _ hi
    have hji := le_of_not_gt (mt mem_range.mpr hi)
    split
    · rename_i h
      rw [le_antisymm (h.trans (hr hji)) (hr (Nat.le_succ i)),sub_self]
    · rfl
  rw [← hs,show (∑ i ∈ range j, (f (r (i+1)) - f (r i))) = f (r j) - f (r 0)
    from sum_range_sub (fun i => f (r i)) j,add_sub_cancel]

def ttRatioJump (f : ℝ → ℂ) (r : ℕ → ℝ) : ℕ → ℂ
  | 0 => f (r 0)
  | i+1 => f (r (i+1)) - f (r i)

theorem tt_ratio_jump_cost (f : ℝ → ℂ) (r : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (n+1), ‖ttRatioJump f r i‖) =
      ‖f (r 0)‖ + ∑ i ∈ range n, ‖f (r (i+1)) - f (r i)‖ := by
  rw [sum_range_succ',add_comm]
  rfl

theorem tt_ratio_order (s : Finset ℝ) (n : ℕ) (hs : s.card = n+1) :
    ∃ r : ℕ → ℝ, Monotone r ∧ (∀ j ≤ n, r j ∈ s) ∧
      (∀ x ∈ s, ∃ j ≤ n, r j = x) ∧ (∀ i < n, r i < r (i+1)) := by
  let e := s.orderEmbOfFin hs
  let a := fun i : ℕ => (⟨min i n,Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n+1))
  refine ⟨fun i => e (a i),fun i j hij => e.monotone (show a i ≤ a j from
    min_le_min_right _ hij),fun i _ => s.orderEmbOfFin_mem hs _,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := (s.orderIsoOfFin hs).surjective ⟨x,hx⟩
    have he : a i.val = i := Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))
    refine ⟨i.val,Nat.le_of_lt_succ i.isLt,?_⟩
    change e (a i.val) = x
    rw [he]
    exact congrArg Subtype.val hi
  intro i hi
  apply e.strictMono
  change min i n < min (i+1) n
  rw [min_eq_left hi.le,min_eq_left hi]
  exact Nat.lt_succ_self _

theorem tt_ratio_cutoffs (s : Finset ℝ) (f : ℝ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hv : ∀ (r : ℕ → ℝ) (n : ℕ), Monotone r → (∀ j ≤ n, r j ∈ s) →
      ‖f (r 0)‖ + (∑ j ∈ range n, ‖f (r (j+1)) - f (r j)‖) ≤ B) :
    ∃ (b : ℕ → ℝ) (a : ℕ → ℂ), (∀ j < s.card, b j ∈ s) ∧
      (∀ i, i+1 < s.card → b i < b (i+1)) ∧ (∑ j ∈ range s.card, ‖a j‖) ≤ B ∧
      ∀ x ∈ s, f x = ∑ j ∈ range s.card, if b j ≤ x then a j else 0 := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · exact ⟨fun _ => 0,fun _ => 0,by simp [hB]⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hs).ne'
  obtain ⟨r,hr,hm,hx,hi⟩ := tt_ratio_order s n hn
  rw [hn]
  refine ⟨r,ttRatioJump f r,fun j hj => hm j (Nat.le_of_lt_succ hj),
    fun j hj => hi j (Nat.lt_of_succ_lt_succ hj),?_,?_⟩
  · rw [tt_ratio_jump_cost]
    exact hv r n hr hm
  intro x h
  obtain ⟨j,hj,rfl⟩ := hx x h
  rw [sum_range_succ',if_pos (hr (Nat.zero_le j)),add_comm]
  exact tt_ratio_telescope f r hr n j hj

theorem tt_ratio_weak_cutoffs {ι : Type} (p : Finset ι) (z w : ι → ℝ)
    (hw : ∀ x ∈ p, w x ≠ 0) (f : ℝ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hv : ∀ (r : ℕ → ℝ) (n : ℕ), Monotone r →
      (∀ j ≤ n, ∃ x ∈ p, |z x| / |w x| = r j) →
      ‖f (r 0)‖ + (∑ j ∈ range n, ‖f (r (j+1)) - f (r j)‖) ≤ B) :
    let s := p.image (fun x => |z x| / |w x|)
    ∃ (b : ℕ → ℝ) (a : ℕ → ℂ), (∀ j < s.card, b j ∈ s) ∧
      (∑ j ∈ range s.card, ‖a j‖) ≤ B ∧
      ∀ x ∈ p, f (|z x| / |w x|) =
        ∑ j ∈ range s.card, if b j * |w x| ≤ |z x| then a j else 0 := by
  intro s
  obtain ⟨b,a,hb,_,ha,hf⟩ := tt_ratio_cutoffs s f B hB
    (fun r n hr h => hv r n hr fun j hj => mem_image.mp (h j hj))
  refine ⟨b,a,hb,ha,?_⟩
  intro x hx
  refine (hf _ (mem_image_of_mem _ hx)).trans (sum_congr rfl fun j _ => ?_)
  simp only [le_div_iff₀ (abs_pos.mpr (hw x hx))]

end QuadraticTwists.Hilbert.Hecke
