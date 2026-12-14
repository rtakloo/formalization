import QuadraticTwists.SlopeTensor

/-! # Bounding a transformed quadratic form without discarding the sharp cutoff -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Offset
open Finset Real Sieve Squarefree
open scoped Classical
variable (A : Box)

def volume (u : A.Place → Bool → ℝ) :=
  ∑ m : Divisor A.Place, cut A.p A.X m * ∏ i, u i (m i)

theorem volume_one (j : A.Place) (u v : A.Place → Bool → ℝ)
    (hn : ∀ i b, 0 ≤ u i b) (he : ∀ i, i ≠ j → u i = v i)
    (hf : u j false ≤ v j false)
    (hs : u j true + u j false ≤ v j true + v j false) :
    volume A u ≤ volume A v := by
  let F (w : A.Place → Bool → ℝ) (m : Divisor A.Place) := cut A.p A.X m * ∏ i, w i (m i)
  have h (m : Divisor A.Place) (hm : m j = true) :
      F u m + F u (flipAt j m) ≤ F v m + F v (flipAt j m) := by
    let r := ∏ i ∈ univ.erase j, u i (m i)
    have hr : 0 ≤ r := prod_nonneg fun i _ => hn _ _
    have e (w : A.Place → Bool → ℝ) (hw : ∀ i, i ≠ j → u i = w i)
        (d : Divisor A.Place) (hd : ∀ i, i ≠ j → m i = d i) :
        F w d = cut A.p A.X d * (w j (d j) * r) := by
      unfold F
      rw [← mul_prod_erase _ _ (mem_univ j)]
      congr 2
      exact prod_congr rfl fun i hi => by
        rw [← hw i (mem_erase.mp hi).1,← hd i (mem_erase.mp hi).1]
    have hd : ∀ i, i ≠ j → m i = flipAt j m i := fun i hi => by simp [flipAt,hi]
    rw [e u (fun _ _ => rfl) m (fun _ _ => rfl),e v he m (fun _ _ => rfl),
      e u (fun _ _ => rfl) _ hd,e v he _ hd,hm,show flipAt j m j = false by simp [flipAt,hm]]
    by_cases hx : index A.p m ≤ A.X
    · rw [cut_smaller _ A.prime_gt j m hm _ hx,cut,if_pos hx]
      simpa only [one_mul,add_mul] using mul_le_mul_of_nonneg_right hs hr
    · rw [cut,if_neg hx,zero_mul,zero_mul,zero_add,zero_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf hr)
        (by unfold cut; split <;> norm_num)
  have ht : (∑ m, (F u m + F u (flipAt j m))) ≤ ∑ m, (F v m + F v (flipAt j m)) := by
    apply sum_le_sum
    intro m _
    cases hm : m j
    · simpa only [flip_twice,add_comm] using h (flipAt j m) (by simp [flipAt,hm])
    · exact h m hm
  rw [sum_add_distrib,sum_add_distrib,flip_sum,flip_sum] at ht

  change volume A u + volume A u ≤ volume A v + volume A v at ht
  linarith

theorem volume_mono (u v : A.Place → Bool → ℝ)
    (hn : ∀ i b, 0 ≤ u i b) (hv : ∀ i b, 0 ≤ v i b)
    (hf : ∀ j, u j false ≤ v j false)
    (hs : ∀ j, u j true + u j false ≤ v j true + v j false) :
    volume A u ≤ volume A v := by
  have h (s : Finset A.Place) : volume A u ≤ volume A (fun i => if i ∈ s then v i else u i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      apply ih.trans
      apply volume_one A j
      · intro i b; split <;> simp [hn,hv]
      · intro i hi; simp [hi]
      · simpa [hj] using hf j
      · simpa [hj] using hs j
  simpa using h univ

def rowSum (M : Block) (b : Bool) := ∑ t, |M b t|

theorem form_bound (M : A.Place → Block) (w : A.Place → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, rowSum (M i) false ≤ w i)
    (hs : ∀ i, rowSum (M i) true + rowSum (M i) false ≤ w i * (1/(A.p i-1)+1)) :
    |Squarefree.form M (cut A.p A.X) (cut A.p A.X)| ≤ (∏ i, w i) * A.normalizer := by
  let v (i : A.Place) (b : Bool) := w i * mass (A.p i) b
  have hv (i : A.Place) (b : Bool) : 0 ≤ v i b := by
    apply mul_nonneg (hw i)
    have := sub_pos.mpr (A.prime_gt i)
    unfold mass
    split <;> positivity
  have he : volume A v = (∏ i, w i) * A.normalizer := by
    simp only [volume,v,prod_mul_distrib,Box.normalizer,H,weight,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [← he]
  refine le_trans ?_ (volume_mono A (fun i => rowSum (M i)) v
    (fun i b => sum_nonneg fun _ _ => abs_nonneg _) hv
    (by simpa [v,mass] using hf) (by simpa [v,mass,mul_add] using hs))
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun m _ => ?_
  simp only [rowSum,Fintype.prod_sum,Finset.mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun n _ => ?_
  rw [abs_mul,abs_mul,tensor,← Finset.abs_prod]
  unfold cut
  split <;> split <;> simp

end QuadraticTwists.Arithmetic.Joint.Offset
