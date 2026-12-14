import QuadraticTwists.Squarefree

/-! # The logarithmic quadratic form, §§10 and 12
The cross terms are paired by toggling a single prime. A divisor containing
that prime contributes only if it is below the cutoff. The smaller divisor
then also lies below the cutoff.
-/
noncomputable section
open Finset
namespace QuadraticTwists.Squarefree
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def flipAt (j : ι) (m : Divisor ι) : Divisor ι := fun i => if i = j then !(m i) else m i
omit [Fintype ι] in
theorem flip_twice (j : ι) (m : Divisor ι) : flipAt j (flipAt j m) = m := by
  funext i
  by_cases h : i = j <;> simp [flipAt,h]

omit [Fintype ι] in
theorem flip_ne (j : ι) (m : Divisor ι) : flipAt j m ≠ m := by
  intro h
  have e := congrFun h j
  cases hj : m j <;> simp [flipAt,hj] at e

def rest (p : ι → ℝ) (j : ι) (m : Divisor ι) :=
  ∏ i ∈ univ.erase j, mass (p i) (m i)
def atPlace (p : ι → ℝ) (j : ι) (i : ι) :=
  if i = j then logBlock (p i) else diag (mass (p i))

theorem sparse (p : ι → ℝ) (j : ι) (m n : Divisor ι)
    (h : ∀ i, i ≠ j → m i = n i) :
    tensor (atPlace p j) m n = rest p j m * logBlock (p j) (m j) (n j) := by
  unfold tensor
  rw [← prod_erase_mul _ _ (mem_univ j)]
  have he : atPlace p j j = logBlock (p j) := by simp [atPlace]
  rw [he]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have hij := (mem_erase.mp hi).1
  simp [atPlace,hij,diag, h i hij]

theorem other_zero (p : ι → ℝ) (j : ι) (m n : Divisor ι)
    (h : n ≠ m) (h' : n ≠ flipAt j m) : tensor (atPlace p j) m n = 0 := by
  by_cases ht : ∀ i, i ≠ j → m i = n i
  · exfalso
    by_cases hj : n j = m j
    · apply h
      funext i
      by_cases hi : i = j
      · exact hi.symm ▸ hj
      · exact (ht i hi).symm
    · apply h'
      funext i
      by_cases hi : i = j
      · subst i
        simp only [flipAt,if_true]
        revert hj
        cases n j <;> cases m j <;> simp
      · simp [flipAt,hi,ht i hi]
  · push_neg at ht
    obtain ⟨i,hi,e⟩ := ht
    exact prod_eq_zero (mem_univ i) (by simp [atPlace,hi,diag,e])

theorem pair_sum (j : ι) (F : Divisor ι → Divisor ι → ℝ)
    (h : ∀ m n, n ≠ m → n ≠ flipAt j m → F m n = 0) :
    (∑ m, ∑ n, F m n) = ∑ m, (F m m + F m (flipAt j m)) := by
  refine sum_congr rfl fun m _ => ?_
  rw [← add_sum_erase _ _ (mem_univ m)]
  congr 1
  exact sum_eq_single_of_mem (flipAt j m) (mem_erase.mpr ⟨flip_ne j m,mem_univ _⟩)
    (fun n hn => h m n (mem_erase.mp hn).1)

theorem cut_smaller (p : ι → ℝ) (hp : ∀ i, 1 < p i) (j : ι)
    (m : Divisor ι) (hm : m j = true) (X : ℝ) (hX : index p m ≤ X) :
    cut p X (flipAt j m) = 1 := by
  apply if_pos
  refine le_trans ?_ hX
  apply prod_le_prod
  · intro i _
    split
    · linarith [hp i]
    · norm_num
  · intro i _
    by_cases h : i = j
    · subst i
      simpa [flipAt,hm] using (hp j).le
    · simp [flipAt,h]

theorem flip_sum (j : ι) (f : Divisor ι → ℝ) :
    (∑ m, f (flipAt j m)) = ∑ m, f m :=
  Equiv.sum_comp (Equiv.mk (flipAt j) (flipAt j) (flip_twice j) (flip_twice j)) f

def slice (p : ι → ℝ) (j : ι) (X : ℝ) :=
  ∑ m : Divisor ι, if m j then cut p X m * rest p j m else 0

/-- The inner sum in the paper is over squarefree d with p_j d ≤ X
and p_j absent from d. The index in slice is m = p_j d. -/
theorem signed_slice (p : ι → ℝ) (hp : ∀ i, 1 < p i) (j : ι) (X : ℝ) :
    -form (fun i => if i = j then D (p i) else A (p i))
      (coeff p (cut p X)) (coeff p (cut p X)) =
    (2/(p j-1)+1/(p j-1)^2) * slice p j X := by
  rw [logarithmic p hp]
  let w := cut p X
  let F := fun m n => w m * w n * tensor (atPlace p j) m n
  have sym (m : Divisor ι) : F (flipAt j m) m = F m (flipAt j m) := by
    have hs : tensor (atPlace p j) (flipAt j m) m = tensor (atPlace p j) m (flipAt j m) := by
      apply prod_congr rfl
      intro i _
      by_cases h : i = j
      · subst i
        cases hm : m j <;> simp [atPlace,flipAt,hm,logBlock]
      · simp [flipAt,h]
    unfold F
    rw [hs,mul_comm (w (flipAt j m))]
  let g := fun m : Divisor ι => if m j then F m (flipAt j m) else 0
  have hcross (m : Divisor ι) : F m (flipAt j m) = g m + g (flipAt j m) := by
    simp only [g,flip_twice,sym]
    cases hm : m j <;> simp [flipAt,hm]
  change -(∑ m, ∑ n, F m n) = _
  rw [pair_sum j F (fun m n h h' => by simp [F,other_zero p j m n h h'])]
  simp_rw [hcross,sum_add_distrib,flip_sum]
  rw [← sum_add_distrib,← sum_add_distrib,← sum_neg_distrib,slice,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  dsimp only [g,F,w]
  rw [sparse p j m m (by simp),sparse p j m (flipAt j m) (fun i hi => by simp [flipAt,hi])]
  cases hm : m j
  · simp [logBlock]
  · have hf : flipAt j m j = false := by simp [flipAt,hm]
    by_cases hX : index p m ≤ X
    · rw [cut_smaller p hp j m hm X hX]
      simp [cut,hX,hf,logBlock]
      ring
    · simp [cut,hX]
end QuadraticTwists.Squarefree
