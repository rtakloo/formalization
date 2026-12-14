import QuadraticTwists.HarmonicBox

/-!
# An absolute bound for the sharp mollifier's first-moment expansion

The prime-index column norm costs (p+2)/(p−1) ≤ p², including equality
at p=2. This deliberately coarse bound suffices with the arbitrary power
saving in (2.2). The argument also works for every profile of absolute
value at most one supported on the same finite support.
-/
noncomputable section
open Finset
namespace QuadraticTwists.Arithmetic.Sieve
open Squarefree

/-- Each selected local divisor contributes at most p². -/
theorem column_bound {p : ℝ} (hp : 2 ≤ p) (b : Bool) :
    (∑ a : Bool, |Squarefree.inv p a b|) ≤ (if b then p else 1)^2 := by
  cases b
  · simp [Fintype.sum_bool,Squarefree.inv]
  have h : 0 < p-1 := by linarith
  have h' : 0 < p := by linarith
  simp only [Fintype.sum_bool,Squarefree.inv,abs_div,abs_neg,
    abs_of_pos h,abs_of_pos h',abs_of_pos (by norm_num : (0:ℝ) < 2),if_true]
  rw [← add_div,div_le_iff₀ h]
  calc
    p+2 ≤ p^2 := by nlinarith
    _ ≤ _ := le_mul_of_one_le_right (sq_nonneg _) (by linarith)

/-- Exact factorization of column sums before majorization. -/
theorem tensor_cost (B : Box) (d : Divisor B.Place) :
    (∑ m, |tensor (fun i => Squarefree.inv (B.p i)) m d|) ≤ (index B.p d)^2 := by
  unfold tensor index
  simp_rw [Finset.abs_prod]
  rw [← Fintype.prod_sum (f := fun i a => |Squarefree.inv (B.p i) a (d i)|),
    ← prod_pow]
  apply Finset.prod_le_prod
  · exact fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  · intro i _
    apply column_bound
    unfold Box.p
    exact_mod_cast (HarmonicBox.in_support B _ i.property).two_le

/-- A nonzero entry requires m to be a divisor of d. -/
theorem triangular (B : Box) (m d : Divisor B.Place)
    (h : tensor (fun i => Squarefree.inv (B.p i)) m d ≠ 0) :
    index B.p m ≤ index B.p d := by
  unfold index
  apply Finset.prod_le_prod
  · intro i _
    split
    · exact (zero_lt_one.trans (B.prime_gt i)).le
    exact zero_le_one
  · intro i _
    cases hm : m i <;> cases hd : d i
    · simp
    · exact (B.prime_gt i).le
    · exfalso
      exact h (prod_eq_zero (mem_univ i) (by simp [hm,hd,Squarefree.inv]))
    · simp

def onBox (B : Box) (w : Divisor B.Place → ℝ) :=
  ∀ d, |w d| ≤ cut B.p B.X d

theorem onBox_sharp (B : Box) : onBox B (cut B.p B.X) := by
  intro d
  unfold cut
  split <;> norm_num

theorem onBox_support (B : Box) {w : Divisor B.Place → ℝ} (hw : onBox B w)
    (m : Divisor B.Place) (h : Squarefree.coeff B.p w m ≠ 0) :
    (HarmonicBox.ix B m : ℝ) ≤ B.X := by
  rw [HarmonicBox.ix_cast]
  by_contra! hl
  apply h
  unfold Squarefree.coeff applyTo
  apply sum_eq_zero
  intro d _
  by_cases hz : tensor (fun i => Squarefree.inv (B.p i)) m d = 0
  · rw [hz,zero_mul]
  have ht : B.X < index B.p d := hl.trans_le (triangular B m d hz)
  have hv := hw d
  rw [cut,if_neg (not_le_of_gt ht)] at hv
  rw [abs_nonpos_iff.mp hv,mul_zero]

theorem sharp_support (B : Box) (m : Divisor B.Place) (h : sharp B.p B.X m ≠ 0) :
    (HarmonicBox.ix B m : ℝ) ≤ B.X :=
  onBox_support B (onBox_sharp B) m h

/-- Only distinct positive integers not exceeding X occur. -/
theorem index_count (B : Box) (hX : 1 ≤ B.X) :
    ((univ.filter fun d => index B.p d ≤ B.X).card : ℝ) ≤ B.X := by
  let S := univ.filter fun d => index B.p d ≤ B.X
  have h : S.image (HarmonicBox.ix B) ⊆ MixedSeries.cut B.X := by
    intro i hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    exact MixedSeries.member (HarmonicBox.ix_pos B d)
      ((HarmonicBox.ix_cast B d).trans_le (mem_filter.mp hd).2)
  have hc := card_le_card h
  rw [card_image_of_injective _ (HarmonicBox.ix_inj B)] at hc
  exact (Nat.cast_le.mpr hc).trans (MixedSeries.count B.X hX)

theorem profile_cost (B : Box) (hX : 1 ≤ B.X)
    {w : Divisor B.Place → ℝ} (hw : onBox B w) :
    (∑ m, |Squarefree.coeff B.p w m|) ≤ B.X^3 := by
  let T (m d : Divisor B.Place) := tensor (fun i => Squarefree.inv (B.p i)) m d
  have h₁ : (∑ m, |Squarefree.coeff B.p w m|) ≤ ∑ d, (index B.p d)^2 * cut B.p B.X d := by
    have h₂ : (∑ m, |Squarefree.coeff B.p w m|) ≤ ∑ m, ∑ d, |T m d * w d| :=
      sum_le_sum fun m _ => abs_sum_le_sum_abs _ _
    apply h₂.trans
    rw [sum_comm]
    refine sum_le_sum fun d _ => ?_
    simp_rw [abs_mul,← sum_mul]
    exact mul_le_mul (tensor_cost B d) (hw d) (abs_nonneg _) (sq_nonneg _)
  apply h₁.trans
  unfold cut
  simp_rw [mul_ite,mul_one,mul_zero]
  rw [← sum_filter]
  refine le_trans (b := ∑ _d ∈ univ.filter (fun d => index B.p d ≤ B.X), B.X^2)
    (sum_le_sum ?_) ?_
  · intro d hd
    have hn : 0 ≤ index B.p d := (HarmonicBox.ix_cast B d) ▸ Nat.cast_nonneg _
    exact pow_le_pow_left₀ hn (mem_filter.mp hd).2 2
  · rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (index_count B hX) (sq_nonneg _)).trans_eq (by ring)

theorem sharp_cost (B : Box) (hX : 1 ≤ B.X) :
    (∑ m, |sharp B.p B.X m|) ≤ B.X^3 :=
  profile_cost B hX (onBox_sharp B)

theorem h_one (B : Box) (hX : 1 ≤ B.X) : 1 ≤ B.normalizer := by
  let z : Divisor B.Place := fun _ => false
  have he : weight B.p z * cut B.p B.X z = 1 := by simp [z,cut,index,hX,weight,mass]
  rw [← he]
  unfold Box.normalizer H
  refine single_le_sum (f := fun d => weight B.p d * cut B.p B.X d) ?_ (mem_univ z)
  intro d _
  have h : 0 ≤ weight B.p d := by
    apply prod_nonneg
    intro i _
    unfold mass
    split
    · exact div_nonneg zero_le_one (sub_nonneg.mpr (B.prime_gt i).le)
    exact zero_le_one
  exact mul_nonneg h ((abs_nonneg _).trans (onBox_sharp B d))



/-- A uniform first-moment discrepancy for the short Hecke atoms
survives summation with a loss of at most X³/2. -/
theorem atom_error_bound (B : Box) (μ : Law B.J.F.d) (hX : 1 ≤ B.X)
    {E : ℝ} (hE : 0 ≤ E)
    (he : ∀ m, (HarmonicBox.ix B m : ℝ) ≤ B.X →
      |μ.avg (B.atom m) - 2 / index B.p m| ≤ E) :
    |B.errorOne μ| ≤ B.X^3*E/2 := by
  have h₁ := h_one B hX
  have h₂ : 0 < 2*B.normalizer := by linarith
  rw [Box.errorOne,abs_div,abs_of_pos h₂]
  have hi : |err₁ μ B.p B.X B.atom| ≤ B.X^3*E := by
    unfold err₁
    apply le_trans (abs_sum_le_sum_abs _ _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (sharp_cost B hX) hE)
    rw [Finset.sum_mul]
    apply sum_le_sum
    intro m _
    by_cases hz : sharp B.p B.X m = 0
    · simp [hz]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (he m (sharp_support B m hz)) (abs_nonneg _)
  exact div_le_div₀ ((abs_nonneg _).trans hi) hi (by norm_num)
    (by linarith)

open Filter Topology

theorem atom_error_zero (B : ℕ → Box) (μ : ∀ k, Law (B k).J.F.d)
    {E : ℕ → ℝ}
    (hX : ∀ᶠ k in atTop, 1 ≤ (B k).X)
    (hE : ∀ᶠ k in atTop, 0 ≤ E k)
    (he : ∀ᶠ k in atTop, ∀ m, (HarmonicBox.ix (B k) m : ℝ) ≤ (B k).X →
      |(μ k).avg ((B k).atom m) - 2 / index (B k).p m| ≤ E k)
    (h : Tendsto (fun k => (B k).X^3*E k) atTop (𝓝 0)) :
    Tendsto (fun k => (B k).errorOne (μ k)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have ht := h.div_const 2
  rw [zero_div] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
  filter_upwards [hX,hE,he] with k hk hk' hk''
  exact atom_error_bound _ (μ k) hk hk' hk''

end QuadraticTwists.Arithmetic.Sieve
