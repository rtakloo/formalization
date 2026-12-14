import QuadraticTwists.PureWindow

/-! # Cancellation with one short marked prime and arbitrary other marks (§16) -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LinearGaussian
open Sieve Finset Real Filter Topology Squarefree Detection HarmonicBox PrimeMoment DetectorIndex
open scoped Classical

variable (A : Box)

theorem short_band {E Y : ℝ} (hh : PrimeSum.Harmonic A E)
    (hc : 0 ≤ A.c) (he : 0 ≤ E) (hy : 1 ≤ Y) (hY : Y ≤ A.X)
    (i : A.Place) (hi : A.p i ≤ Y)
    (g : Divisor A.Place → ℝ) (hg : ∀ d, 0 ≤ g d ∧ g d ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ A.X) :
    |S A.p x g - S A.p (x/A.p i) g| ≤ A.c * log Y + 2*E := by
  have hp := A.prime_gt i
  have hp' := zero_lt_one.trans hp
  have hle := div_le_self hx hp.le
  by_cases ht : 1 ≤ x/A.p i
  · refine (band A g hg hle).trans ?_
    have hv := (abs_le.mp (hh _ (ht.trans hle) hu)).2
    have hw := (abs_le.mp (hh _ ht (hle.trans hu))).1
    rw [log_div (zero_lt_one.trans_le (ht.trans hle)).ne' hp'.ne'] at hw
    linarith [mul_le_mul_of_nonneg_left (log_le_log hp' hi) hc]
  have hz : S A.p (x/A.p i) g = 0 := by
    refine sum_eq_zero fun d _ => ?_
    have h : 1 ≤ index A.p d := by rw [← ix_cast]; exact_mod_cast ix_pos A d
    simp [cut,not_le.mpr ((lt_of_not_ge ht).trans_le h)]
  have hn := order_sum A.p A.prime_gt hle g g (fun d => (hg d).1) (fun _ => le_rfl)
  rw [hz] at hn
  rw [hz,sub_zero,abs_of_nonneg hn]
  have hxy := (div_lt_one hp').mp (lt_of_not_ge ht)
  refine (order_sum A.p A.prime_gt (hxy.le.trans hi) g (fun _ => 1)
    (fun d => (hg d).1) (fun d => (hg d).2)).trans ?_
  simp only [S,mul_one]
  change H A.p (cut A.p Y) ≤ _
  linarith [(abs_le.mp (hh Y hy hY)).2]

theorem one_short_mark {E Y : ℝ} (hh : PrimeSum.Harmonic A E)
    (hc : 0 ≤ A.c) (he : 0 ≤ E) (hy : 1 ≤ Y) (hY : Y ≤ A.X)
    (i : A.Place) (hi : A.p i ≤ Y)
    (T : Finset A.Place) (ht : i ∉ T)
    (g : Divisor A.Place → ℝ) (hg : ∀ d, 0 ≤ g d ∧ g d ≤ 1)
    (hf : ∀ j ∈ insert i T, ∀ d, g (flipAt j d) = g d)
    {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ A.X) :
    |marked A (insert i T) g x| ≤ 2^T.card * (A.c * log Y + 2*E) := by
  induction T using Finset.induction_on generalizing g x with
  | empty =>
    rw [peel A ∅ g x ht (hf i (mem_insert_self _ _))]
    simp only [marked,prod_empty,one_mul,card_empty,pow_zero]
    apply short_band A hh hc he hy hY i hi _ _ hx hu
    intro d
    unfold omitAt
    split
    · norm_num
    · exact hg d
  | @insert j T hj ih =>
    obtain ⟨hne,ht'⟩ := not_or.mp (by simpa only [mem_insert] using ht)
    have hj' : j ∉ insert i T := by simp [Ne.symm hne,hj]
    rw [insert_comm,peel A _ g x hj' (hf j (by simp)),card_insert_of_not_mem hj,pow_succ]
    have hg' (d : Divisor A.Place) : 0 ≤ omitAt A j g d ∧ omitAt A j g d ≤ 1 := by
      unfold omitAt; split; norm_num; exact hg d
    have hf' (l : A.Place) (hl : l ∈ insert i T) (d : Divisor A.Place) :
        omitAt A j g (flipAt l d) = omitAt A j g d := by
      have hne' : j ≠ l := fun e => hj' (e.symm ▸ hl)
      unfold omitAt
      rw [hf l (by rw [insert_comm]; exact mem_insert_of_mem hl)]
      simp [flipAt,hne']
    have hp := A.prime_gt j
    exact (abs_sub _ _).trans ((add_le_add
      (ih ht' _ hg' hf' hx hu)
      (ih ht' _ hg' hf' (div_nonneg hx (by linarith)) ((div_le_self hx hp.le).trans hu))).trans_eq
        (by ring))

theorem marks_mul (n m : ℕ) :
    markedSet A (n*m) = markedSet A n ∪ markedSet A m := by
  ext i
  simp [markedSet,(in_support A _ i.property).dvd_mul]

theorem marks_single {p : ℕ} (hp : p.Prime) : (markedSet A p).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  exact Subtype.ext (((Nat.prime_dvd_prime_iff_eq (in_support A _ i.property) hp).mp
    (mem_filter.mp hi).2).trans (((Nat.prime_dvd_prime_iff_eq (in_support A _ j.property) hp).mp
    (mem_filter.mp hj).2).symm))

theorem marks_active {X : ℝ} {a : Ix} (ha : a ∈ active X) :
    (markedSet A (idx a)).card ≤ 2 := by
  rcases a with p|⟨p,r⟩
  · exact (marks_single A (single ha).1).trans (by decide)
  · obtain ⟨hp,hr,_⟩ := double ha
    rw [idx,marks_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (marks_single A hp) (marks_single A hr))

end QuadraticTwists.Arithmetic.Joint.LinearGaussian
