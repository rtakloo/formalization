import QuadraticTwists.CrossOmit

/-! # Installing arbitrary marked blocks over a controlled signed rectangle -/
noncomputable section
namespace QuadraticTwists.MixedSeries
open Real Finset Arithmetic Squarefree Arithmetic.Joint.Offset
open scoped Classical

def runBlocks (M : ℕ → Block) (S : Finset ℕ) (f : Plane) (x y : ℝ) :=
  ∑ m : ↥S → Bool, ∑ n : ↥S → Bool,
    (∏ j : ↥S, M j.val (m j) (n j)) * f (x / vol S m) (y / vol S n)

theorem run_empty (M : ℕ → Block) (f : Plane) : runBlocks M ∅ f = f := by
  funext x y
  simp [runBlocks,vol]

theorem run_insert (M : ℕ → Block) (S : Finset ℕ) {p : ℕ} (ho : p ∉ S)
    (f : Plane) (x y : ℝ) :
    runBlocks M (insert p S) f x y =
      ∑ u : Bool, ∑ v : Bool, M p u v *
        runBlocks M S f (x / (if u then (p:ℝ) else 1)) (y / (if v then (p:ℝ) else 1)) := by
  unfold runBlocks
  simp_rw [split_sum ho]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun n _ => ?_
  simp only [vol,split_prod ho,split_here,split_old,mul_assoc,div_div]

theorem run_union (M : ℕ → Block) (T S : Finset ℕ) (hd : Disjoint T S) (f : Plane) :
    runBlocks M (T ∪ S) f = runBlocks M T (runBlocks M S f) := by
  induction T using Finset.induction_on with
  | empty => rw [empty_union,run_empty]
  | @insert p T ho ih =>
    obtain ⟨hp,ht⟩ := disjoint_insert_left.mp hd
    have hu : p ∉ T ∪ S := by simp [hp,ho]
    funext x y
    rw [insert_union,run_insert _ _ hu,run_insert _ _ ho,ih ht]

theorem run_plain (R : Pair) (M : ℕ → Block) (S : Finset ℕ)
    (h : ∀ p ∈ S, M p = entry p (MixedDiagonal.ψ R p)) (f : Plane) :
    runBlocks M S f = evolve (MixedDiagonal.ψ R) S f := by
  funext x y
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  congr 1
  exact prod_congr rfl fun i _ => by rw [h i.val i.property]

theorem run_total (S : Finset ℕ) (M : ℕ → Block) :
    (∑ m : ↥S → Bool, ∑ n : ↥S → Bool, ∏ j : ↥S, M j.val (m j) (n j)) =
    ∏ p ∈ S, total (M p) := by
  have he : (∏ j : ↥S, total (M j.val)) = ∏ p ∈ S, total (M p) :=
    Finset.prod_coe_sort S (fun p => total (M p))
  rw [← he]
  simp only [total,Fintype.prod_sum]

theorem vol_bound (S : Finset ℕ) {Y : ℝ} (hy : 1 ≤ Y) (hs : ∀ p ∈ S, (p:ℝ) ≤ Y)
    (m : ↥S → Bool) : vol S m ≤ Y^S.card := by
  have hh : (∏ _ : ↥S, Y) = Y^S.card := by simp
  rw [← hh]
  refine prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
  · split <;> positivity
  · split; exact hs _ i.property; exact hy

theorem run_error (S : Finset ℕ) (M : ℕ → Block) (hs : ∀ p ∈ S, Nat.Prime p)
    {Y X A c : ℝ} (hy : 1 ≤ Y) (ht : ∀ p ∈ S, (p:ℝ) ≤ Y)
    (ha : 0 ≤ A) {f : Plane} (h : Controlled X A (f - fun _ _ => c)) :
    |runBlocks M S f X X - (∏ p ∈ S, total (M p)) * c| ≤
      (∏ p ∈ S, total (absolute (M p))) * (A*(1+2*S.card*log Y)) := by
  rw [runBlocks,← run_total,← run_total,sum_mul,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
  rw [sum_mul,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  rw [← mul_sub,abs_mul,Finset.abs_prod]
  have hv (u : ↥S → Bool) : log (vol S u) ≤ S.card * log Y := by
    simpa only [log_pow] using log_le_log (zero_lt_one.trans_le (vol_ge_one hs u))
      (vol_bound S hy ht u)
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => abs_nonneg _)
  apply (h _ _ (vol_ge_one hs m) (vol_ge_one hs n)).trans
  exact mul_le_mul_of_nonneg_left (by linarith [hv m,hv n]) ha

end QuadraticTwists.MixedSeries
