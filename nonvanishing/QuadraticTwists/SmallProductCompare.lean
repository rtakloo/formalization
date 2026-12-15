import QuadraticTwists.SmallProductPad
import QuadraticTwists.CrossEstimate

/-! # Theorem 20.3. Local cancellation on the common unramified short set

All unmarked primes, even those missing from one or both boxes,
remain in the masked bilinear estimate. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.SmallProduct
open Finset Real Squarefree Joint Joint.Cross HarmonicBox SharpDiagonal
open Joint.Offset (total absolute nextRow rowSum)
open MixedSeries (sharpBlocks)
open scoped Classical

variable {R : Pair} {A L G : Box} {T : Finset ℕ} {Y : ℝ}
  {g : A.Place → ℕ → ℝ} {w : A.Place → ℝ}

theorem local_return (h : Fits R A L G) (j : A.Place)
    (hl : j.val ∈ L.support) (hr : j.val ∈ G.support) (g : A.Place → ℕ → ℝ) :
    total (changed R A g j) =
      Cross.residual R j (g j) 0 * total (MixedSeries.entry (A.p j) (MixedDiagonal.ψ R j.val)) := by
  have h₁ : alpha R.D₁ j.val ^ 2 = 1 / A.p j := by
    rw [← h.twistL]
    exact alpha_support L ⟨j.val,hl⟩
  have h₂ : alpha R.D₂ j.val ^ 2 = 1 / A.p j := by
    rw [← h.twistG]
    exact alpha_support G ⟨j.val,hr⟩
  have he : changed R A (start R A) j =
      MixedSeries.entry (A.p j) (MixedDiagonal.ψ R j.val) := by
    simpa [masked,plain,mask,hl,hr,Box.p,funext_iff] using masked_initial h j
  have ht (u : A.Place → ℕ → ℝ) :
      total (changed R A u j) * MixedSeries.scale (A.p j) (MixedDiagonal.ψ R j.val) =
        Cross.residual R j (u j) 0 := by
    have hp0 := zero_lt_one.trans (A.prime_gt j)
    have hp1 := sub_pos.mpr (A.prime_gt j)
    rw [MixedSeries.scale,← mixed_local_sign R A,mul_div_cancel_left₀ _ hp0.ne',Cross.residual,
      ← mul_div_assoc]
    congr 1
    simp only [removeRow,h₁,h₂,nextRow,if_true,if_false,Nat.succ_ne_zero,
      Nat.add_sub_cancel,zero_add,add_zero]
    norm_num [total,changed,blocks,block,Fintype.sum_bool,join,transpose,inv]
    field_simp
    ring
  apply mul_right_cancel₀ (scale_pos R j).ne'
  rw [ht,mul_assoc,← he,ht,residual_initial]
  simp [Offset.vacuum]

def baseline (R : Pair) (A L G : Box) :=
  sharpBlocks A.support (plain R L.support G.support) A.X

def budget (R : Pair) (A : Box) (Y : ℝ) (d : ℕ) :=
  (1 + 6^d) * expense R A.support A.X (A.X/Y^d)

theorem budget_nonneg (R : Pair) (A : Box) (Y : ℝ) (d : ℕ) :
    0 ≤ budget R A Y d :=
  mul_nonneg (by positivity) (expense_pos R (in_support A) _ _)

theorem marks (h : Fits R A L G) (hx : 1 ≤ A.X) (hy : 1 ≤ Y)
    (ht : T ⊆ L.support) (ht' : T ⊆ G.support)
    (hp : ∀ p ∈ T, (p:ℝ) ≤ Y) {d : ℕ} (hd : T.card ≤ d)
    (hw : ∀ i, Budget R i (g i) (w i) T) :
    |form (masked A L G (changed R A g)) (cut A.p A.X) (cut A.p A.X) -
      (∏ i, Cross.residual R i (g i) 0) * baseline R A L G| ≤
      (∏ i, w i) * budget R A Y d := by
  have hT := ht.trans h.left
  let M (p : ℕ) : Block := if h : p ∈ A.support then
    masked A L G (changed R A g) ⟨p,h⟩ else fun _ _ => 0
  have he (i : A.Place) : M i.val = masked A L G (changed R A g) i := by simp [M,i.property]
  have ho (i : A.Place) (h : i.val ∉ T) : g i = start R A i ∧ w i = 1 := by
    simpa only [Budget,if_neg h] using hw i
  have hh (i : A.Place) (hi : i.val ∉ T) :
      M i.val = plain R L.support G.support i.val := by
    rw [he,← masked_initial h i]
    funext a b
    simp only [masked,changed,blocks,(ho i hi).1]
  have hu (i : A.Place) (hi : i.val ∈ T) : M i.val = changed R A g i := by
    rw [he]
    funext a b
    simp [masked,mask,ht hi,ht' hi]
  have hm (p : ℕ) (hi : p ∈ T) :
      plain R L.support G.support p = MixedSeries.entry p (MixedDiagonal.ψ R p) := by
    funext a b
    simp [plain,mask,ht hi,ht' hi]
  have hv : (∏ p ∈ T, total (M p)) = (∏ i, Cross.residual R i (g i) 0) *
      ∏ p ∈ T, total (plain R L.support G.support p) := by
    let r (p : ℕ) := if h : p ∈ A.support then Cross.residual R ⟨p,h⟩ (g ⟨p,h⟩) 0 else 1
    have hr : (∏ p ∈ T, r p) = ∏ i, Cross.residual R i (g i) 0 := by
      apply product_restrict hT
      · intro i _
        simp [r,i.property]
      · intro i hi
        rw [(ho i hi).1,residual_initial]; rfl
    rw [← hr,← prod_mul_distrib]
    refine prod_congr rfl fun p hi => ?_
    let i : A.Place := ⟨p,hT hi⟩
    rw [hm p hi,show M p = _ from hu i hi,local_return h i (ht hi) (ht' hi)]
    simp only [r,dif_pos (hT hi)]
    rfl
  have hb := relative_marks R L.support G.support hT (in_support A) M (zero_le_one.trans hx)
    hy hp hd (fun p h => hh ⟨p,h⟩) hm hv
  have hn : (∏ p ∈ T, total (absolute (M p))) ≤ ∏ i, w i := by
    let v (i : A.Place) := if i.val ∈ T then total (absolute (M i.val)) else 1
    rw [product_restrict hT _ v (fun i hi => (if_pos hi).symm) (fun i hi => if_neg hi)]
    refine prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
    · unfold v; split
      · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
      · norm_num
    · unfold v; split
      · rename_i hi
        have hh' := hw i
        rw [Budget,if_pos hi] at hh'
        rw [hu i hi,total,Fintype.sum_bool]
        change rowSum (changed R A g i) true + rowSum (changed R A g i) false ≤ _
        linarith [marked_row R i g hh' true,marked_row R i g hh' false]
      · rename_i hi; exact (ho i hi).2.ge
  rw [sharpBlocks,funext he] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right hn (budget_nonneg R A Y d))

end QuadraticTwists.Arithmetic.Sieve.SmallProduct
