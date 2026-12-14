import QuadraticTwists.CrossRows

/-! # Applying the signed estimate to a single mixed walk -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Cross
open Finset Real Sieve HarmonicBox TraceError Squarefree
open Offset (Factors total absolute rowSum)
open MixedSeries (Uniform allowance baseTerm sharpBlocks)
open scoped Classical

variable {A : Box} {R : Pair} {P T : Finset ℕ} {C Y : ℝ}
  {g : A.Place → ℕ → ℝ} {w : A.Place → ℝ}

theorem product_restrict (ht : T ⊆ A.support) (F : ℕ → ℝ) (v : A.Place → ℝ)
    (hin : ∀ i : A.Place, i.val ∈ T → F i.val = v i)
    (hout : ∀ i : A.Place, i.val ∉ T → v i = 1) :
    ∏ p ∈ T, F p = ∏ i, v i := by
  let V (p : ℕ) := if h : p ∈ A.support then v ⟨p,h⟩ else 1
  have he (i : A.Place) : V i.val = v i := by simp [V,i.property]
  calc
    _ = ∏ p ∈ T, V p := prod_congr rfl fun p hp =>
      (hin ⟨p,ht hp⟩ hp).trans (he ⟨p,ht hp⟩).symm
    _ = ∏ p ∈ A.support, V p := prod_subset ht fun p hp hn =>
      (he ⟨p,hp⟩).trans (hout ⟨p,hp⟩ hn)
    _ = _ := by rw [← Finset.prod_coe_sort A.support V]; exact prod_congr rfl fun i _ => he i

theorem allowance_pos (hc : 0 ≤ C) (hx : 1 ≤ A.X) (hy : 1 ≤ Y) (d : ℕ) :
    0 ≤ allowance C A.X Y d := by
  have := log_nonneg hx
  have := log_nonneg hy
  unfold allowance; positivity

theorem compare (hr : Good R A) (hs : A.support = primes A.X \ P)
    (hc : 0 ≤ C) (hu : Uniform R P C) (hx : 1 ≤ A.X) (hy : 1 ≤ Y)
    (ht : T ⊆ A.support) (hp : ∀ p ∈ T, (p:ℝ) ≤ Y) {d : ℕ} (hd : T.card ≤ d)
    (hw : ∀ i, Budget R i (g i) (w i) T) :
    |Squarefree.form (changed R A g) (cut A.p A.X) (cut A.p A.X) -
      (∏ i, residual R i (g i) 0) * baseTerm R P A.X| ≤ (∏ i, w i) * allowance C A.X Y d := by
  let M (p : ℕ) : Block := if h : p ∈ A.support then changed R A g ⟨p,h⟩ else fun _ _ => 0
  have he (i : A.Place) : M i.val = changed R A g i := by simp [M,i.property]
  have ho (i : A.Place) (h : i.val ∉ T) : g i = start R A i ∧ w i = 1 := by
    simpa only [Budget,if_neg h] using hw i
  have hh (i : A.Place) (h : i.val ∉ T) :
      M i.val = MixedSeries.entry (A.p i) (MixedDiagonal.ψ R i.val) := by
    rw [he,← untouched hr,changed,changed,blocks,blocks,(ho i h).1]
  have hb := hu A.X Y hx hy A.support T hs ht hp d hd M (fun p h => hh ⟨p,h⟩)
  have hm : (∏ p ∈ T, total (M p) * MixedSeries.scale p (MixedDiagonal.ψ R p)) =
      ∏ i, residual R i (g i) 0 := by
    apply product_restrict ht
    · intro i _
      rw [he]; exact total_scale R i hr g
    · intro i hi
      rw [(ho i hi).1,residual_initial]; rfl
  have hn : (∏ p ∈ T, total (absolute (M p))) ≤ ∏ i, w i := by
    let v (i : A.Place) := if i.val ∈ T then total (absolute (M i.val)) else 1
    rw [product_restrict ht _ v (fun i hi => (if_pos hi).symm) (fun i hi => if_neg hi)]
    refine prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
    · unfold v; split
      · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
      · norm_num
    · unfold v; split
      · rename_i hi
        have hh' := hw i
        rw [Budget,if_pos hi] at hh'
        rw [he,total,Fintype.sum_bool]
        change rowSum (changed R A g i) true + rowSum (changed R A g i) false ≤ _
        linarith [marked_row R i g hh' true,marked_row R i g hh' false]
      · rename_i hi; exact (ho i hi).2.ge
  rw [hm,sharpBlocks,funext he] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right hn (allowance_pos hc hx hy d))

theorem fixed_uniform {Q : Pair} (h₁ : R.D₁ = Q.D₁) (h₂ : R.D₂ = Q.D₂)
    (hu : Uniform Q P C) : Uniform R P C := by
  obtain ⟨hl,hψ⟩ := fixed_characters h₁ h₂
  simpa only [Uniform,baseTerm,MixedSeries.omitted,hl,hψ] using hu

end QuadraticTwists.Arithmetic.Joint.Cross
