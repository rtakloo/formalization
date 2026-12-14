import QuadraticTwists.SlopeMass

/-! # First visits and repeated visits in the square offset -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Offset
open Finset Real Sieve HarmonicBox SharpDiagonal Squarefree DetectorIndex
open scoped Classical

variable {A : Box} (j : A.Place)

theorem root_ge : 1 ≤ √(A.p j) := one_le_sqrt.mpr (A.prime_gt j).le

theorem alpha_root : |alpha A.J.D j.val| * √(A.p j) ≤ 1 := by
  have h := A.prime_gt j
  have hp : 0 < A.p j := by linarith
  rw [alpha,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  change _ / √(A.p j) * √(A.p j) ≤ _
  rw [div_mul_cancel₀ _ (sqrt_pos.mpr hp).ne']
  exact (Complex.abs_re_le_norm _).trans (A.J.D.χ.norm_le_one _)

theorem original : changed A (initial A) j = diag (mass (A.p j)) := by
  have he : blocks A (initial A) j = Squarefree.A (A.p j) := by
    funext a b
    have ha : alpha A.J.D j.val ^ 2 = 1 / A.p j := alpha_support A j
    have hp : 0 < A.p j := zero_lt_one.trans (A.prime_gt j)
    cases a <;> cases b <;> norm_num [blocks,block,initial,Squarefree.A,ha]
    all_goals try rw [show alpha A.J.D j.val * (alpha A.J.D j.val * 2) =
        alpha A.J.D j.val ^ 2 * 2 by ring,ha]
    all_goals field_simp <;> ring
  rw [changed,he,local_A (A.prime_gt j)]

def Small (g : ℕ → ℝ) (w : ℝ) :=
  0 ≤ w ∧ |g 0| ≤ w ∧ ∀ r : ℕ, |g r| ≤ w * √(A.p j) * ((r:ℝ)+1)

theorem next_size (g : ℕ → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ r : ℕ, |g r| ≤ C * ((r:ℝ)+1)) (r : ℕ) :
    |nextRow g r| ≤ 3*C*((r:ℝ)+1) := by
  apply (abs_add_le _ _).trans
  have hh := h (r+1)
  push_cast at hh
  cases r with
  | zero => simp only [if_true,abs_zero,Nat.cast_zero] at *; linarith
  | succ r =>
    rw [if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel]
    push_cast at *
    nlinarith [h r]

theorem first_visit : Small j (nextRow (initial A j)) (3 / √(A.p j)) := by
  have hp := zero_lt_one.trans_le (root_ge j)
  refine ⟨by positivity,?_,?_⟩
  · simp only [nextRow,if_true,add_zero,initial,zero_add,pow_one,Nat.cast_one,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1+1)]
    apply (le_div_iff₀ hp).mpr
    linarith [alpha_root j]
  · intro r
    rw [div_mul_cancel₀ _ hp.ne']
    have hh (k : ℕ) : |initial A j k| ≤ 1 * ((k:ℝ)+1) := by
      rw [initial,abs_mul,abs_pow,abs_of_pos (by positivity : (0:ℝ)<k+1)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_one₀ (abs_nonneg _) (alpha_le_one _ (in_support A _ j.property).pos)) (by positivity)
    simpa using next_size _ zero_le_one hh r

theorem revisit {g : ℕ → ℝ} {w : ℝ} (h : Small j g w) :
    Small j (nextRow g) (3 * w * √(A.p j)) := by
  obtain ⟨hw,_,hg⟩ := h
  have hn := next_size g (by positivity) hg
  refine ⟨by positivity,?_,fun r => (hn r).trans ?_⟩
  · simpa [mul_assoc] using hn 0
  · rw [← mul_assoc 3 w]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (root_ge j))
      (by positivity)

theorem inv_bound (a b : Bool) : |inv (A.p j) a b| ≤ 2 := by
  have hp : 2 ≤ A.p j := by unfold Box.p; exact_mod_cast (in_support A _ j.property).two_le
  have hh : 0 < A.p j - 1 := by linarith
  cases a <;> cases b <;> simp [inv,abs_div,abs_of_pos hh,abs_of_pos (by linarith : 0 < A.p j)]
  all_goals apply (div_le_iff₀ hh).mpr; linarith

theorem join_bound (M N : Block) {u v : ℝ} (hm : ∀ a b, |M a b| ≤ u)
    (hn : ∀ a b, |N a b| ≤ v) (a b : Bool) : |join M N a b| ≤ 2*(u*v) := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [Fintype.sum_bool,two_mul]
  apply add_le_add <;> rw [abs_mul] <;>
    exact mul_le_mul (hm _ _) (hn _ _) (abs_nonneg _) ((abs_nonneg _).trans (hm a b))

theorem marked_row (g : A.Place → ℕ → ℝ) {w : ℝ} (h : Small j (g j) w)
    (a : Bool) : rowSum (changed A g j) a ≤ 128*w := by
  obtain ⟨hw,hz,hh⟩ := h
  have ht : |alpha A.J.D j.val| ≤ 1 := alpha_le_one _ (in_support A _ j.property).pos
  have hm (r : ℕ) : |alpha A.J.D j.val| * |g j r| ≤ w*((r:ℝ)+1) := by
    apply (mul_le_mul_of_nonneg_left (hh r) (abs_nonneg _)).trans
    calc
      _ = (|alpha A.J.D j.val| * √(A.p j)) * (w*((r:ℝ)+1)) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (alpha_root j)
  have hb (a b : Bool) : |blocks A g j a b| ≤ 4*w := by
    cases a <;> cases b <;> simp only [blocks,block,abs_mul,abs_pow]
    · linarith
    · have := hm 1; norm_num at this; linarith
    · have := hm 1; norm_num at this; linarith
    · apply (mul_le_mul (pow_le_of_le_one (abs_nonneg _) ht (by decide : 2 ≠ 0))
        (abs_add_le _ _) (abs_nonneg _) (abs_nonneg _)).trans
      rw [mul_add]
      have h2 := hm 2
      have h0 := hm 0
      norm_num at h2 h0
      linarith
  have hv := join_bound (transpose (inv (A.p j))) _
    (fun a b => inv_bound j b a) (join_bound _ _ hb (inv_bound j))
  rw [rowSum,Fintype.sum_bool,changed]
  linarith [hv a true,hv a false]

/-- A local budget equals one until the first visit. -/
def Budget (g : ℕ → ℝ) (w : ℝ) (T : Finset ℕ) :=
  if j.val ∈ T then Small j g (w/256) else g = initial A j ∧ w = 1

variable {g : A.Place → ℕ → ℝ} {w : A.Place → ℝ} {T : Finset ℕ}

theorem budget_pos (h : Budget j (g j) (w j) T) : 0 ≤ w j := by
  unfold Budget at h
  split at h
  · linarith [h.1]
  · rw [h.2]; norm_num

theorem budget_rows (h : Budget j (g j) (w j) T) :
    rowSum (changed A g j) false ≤ w j ∧
    rowSum (changed A g j) true + rowSum (changed A g j) false ≤ w j * (1/(A.p j-1)+1) := by
  have hw := budget_pos j h
  unfold Budget at h
  split at h
  · have h1 := marked_row j g h false
    have h2 := marked_row j g h true
    have ht : 0 ≤ 1/(A.p j-1) := one_div_nonneg.mpr (sub_nonneg.mpr (A.prime_gt j).le)
    constructor
    · linarith
    · nlinarith
  · have he : changed A g j = diag (mass (A.p j)) := by
      rw [← original j,changed,changed,blocks,blocks,h.1]
    have := sub_pos.mpr (A.prime_gt j)
    simp [he,h.2,rowSum,Fintype.sum_bool,Squarefree.diag,mass,abs_of_pos (inv_pos.mpr this)]

def charge (T : Finset ℕ) := if j.val ∈ T then 3 * √(A.p j) else 768 / √(A.p j)

theorem update_budget (h : ∀ i, Budget i (g i) (w i) T) :
    ∀ i, Budget i ((Function.update g j (nextRow (g j))) i)
      ((Function.update w j (charge j T * w j)) i) (insert j.val T) := by
  intro i
  by_cases he : i = j
  · subst i
    simp only [Function.update_self,Budget,mem_insert_self,if_true,charge]
    have hj := h j
    unfold Budget at hj
    split at hj
    · rename_i ht
      rw [if_pos ht,show 3 * √(A.p j) * w j / 256 = 3 * (w j / 256) * √(A.p j) by ring]
      exact revisit j hj
    · rename_i ht
      rw [if_neg ht,hj.1,hj.2,show 768 / √(A.p j) * 1 / 256 = 3 / √(A.p j) by ring]
      exact first_visit j
  · have hn : i.val ≠ j.val := fun e => he (Subtype.ext e)
    simpa only [Budget,Function.update_of_ne he,mem_insert,hn,false_or] using h i

theorem budget_form {c : ℝ} {f : ℕ → ℝ} (hf : Factors A univ f c g)
    (h : ∀ i, Budget i (g i) (w i) T) :
    |MixedTransport.paired A A (WalkTrace.contract f 1)| ≤ |c| * ((∏ i, w i) * A.normalizer) := by
  rw [tensor_identity hf,abs_mul]
  exact mul_le_mul_of_nonneg_left (form_bound A _ w (fun i => budget_pos i (h i))
    (fun i => (budget_rows i (h i)).1) (fun i => (budget_rows i (h i)).2)) (abs_nonneg _)

end QuadraticTwists.Arithmetic.Joint.Offset
