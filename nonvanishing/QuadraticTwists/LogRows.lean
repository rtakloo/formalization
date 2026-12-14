import QuadraticTwists.WickConstant

/-! # The index logarithm as a sum of single-place insertions -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Offset
open Finset Real Sieve HarmonicBox SharpDiagonal TraceError Squarefree
open scoped Classical

variable {A : Box} (j : A.Place)

def derivativeRow (r : ℕ) := initial A j r * ((r:ℝ)/2)

theorem derivative_block :
    changed A (derivativeRow (A := A)) j = logBlock (A.p j) := by
  have he : blocks A (derivativeRow (A := A)) j = Squarefree.D (A.p j) := by
    funext a b
    have ha : alpha A.J.D j.val ^ 2 = 1 / A.p j := alpha_support A j
    have hp : 0 < A.p j := zero_lt_one.trans (A.prime_gt j)
    cases a <;> cases b <;> norm_num [blocks,block,derivativeRow,initial,Squarefree.D,ha]
    all_goals ring_nf
    all_goals rw [ha]; ring
  rw [changed,he,local_D (A.prime_gt j)]

theorem derivative_size (r : ℕ) : |derivativeRow j r| ≤ 4*((r:ℝ)+1) := by
  let x := |alpha A.J.D j.val|
  have hx : x ≤ 3/4 := by
    have h : 2 ≤ A.p j := by unfold Box.p; exact_mod_cast (in_support A _ j.property).two_le
    have hs : x^2 = 1/A.p j := (sq_abs _).trans (alpha_support A j)
    nlinarith [hs,one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) h]
  have hn : 0 ≤ x := abs_nonneg _
  have ht (k : ℕ) : x^k * (k:ℝ) ≤ 4 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,Nat.cast_succ,show x^k*x*((k:ℝ)+1) = x*(x^k*k) + x^k*x by ring]
      exact (add_le_add (mul_le_mul_of_nonneg_left ih hn)
        (mul_le_of_le_one_left hn (pow_le_one₀ hn (by linarith)))).trans (by linarith)
  rw [derivativeRow,initial,abs_mul,abs_mul,abs_pow,abs_of_pos (by positivity : (0:ℝ)<r+1),
    abs_of_nonneg (by positivity : (0:ℝ)≤r/2)]
  change x^r * _ * _ ≤ _
  rw [show x^r*((r:ℝ)+1)*(r/2) = (x^r*r/2)*((r:ℝ)+1) by ring]
  exact mul_le_mul_of_nonneg_right (by linarith [ht r]) (by positivity)

theorem derivative_first : Small j (nextRow (derivativeRow j)) (4*(3 / √(A.p j))) := by
  have hp := zero_lt_one.trans_le (root_ge j)
  refine ⟨by positivity,?_,?_⟩
  · norm_num [nextRow,derivativeRow,initial,abs_mul]
    rw [← mul_div_assoc,le_div_iff₀ hp]
    rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith [alpha_root j]
  · intro r
    rw [mul_assoc 4,div_mul_cancel₀ _ hp.ne',show (4:ℝ)*3=3*4 by norm_num]
    exact next_size _ (by norm_num) (derivative_size j) r

def LogBudget (h : ℕ → ℝ) (w : ℝ) (T : Finset ℕ) :=
  if j.val ∈ T then Small j h (4*(w/256)) else h = derivativeRow j ∧ w = 1

variable {g h : A.Place → ℕ → ℝ} {w : A.Place → ℝ} {T : Finset ℕ}

theorem log_update (hh : ∀ i, LogBudget i (h i) (w i) T) :
    ∀ i, LogBudget i ((Function.update h j (nextRow (h j))) i)
      ((Function.update w j (charge j T * w j)) i) (insert j.val T) := by
  intro i
  by_cases he : i = j
  · subst i
    simp only [Function.update_self,LogBudget,mem_insert_self,if_true,charge]
    have hj := hh j
    unfold LogBudget at hj
    split at hj
    · rename_i ht
      rw [if_pos ht,show 4*(3 * √(A.p j) * w j / 256) =
        3 * (4*(w j / 256)) * √(A.p j) by ring]
      exact revisit j hj
    · rename_i ht
      rw [if_neg ht,hj.1,hj.2,show 768 / √(A.p j) * 1 / 256 = 3 / √(A.p j) by ring]
      exact derivative_first j
  · have hn : i.val ≠ j.val := fun e => he (Subtype.ext e)
    simpa only [LogBudget,Function.update_of_ne he,mem_insert,hn,false_or] using hh i

def replaceRow (g h : A.Place → ℕ → ℝ) := Function.update g j (h j)

theorem update_replace (g h : A.Place → ℕ → ℝ) (k : A.Place) :
    Function.update (replaceRow j g h) k (nextRow (replaceRow j g h k)) =
    replaceRow j (Function.update g k (nextRow (g k))) (Function.update h k (nextRow (h k))) := by
  funext i
  by_cases e : i = k
  · subst i
    by_cases e : k = j
    · subst k; simp [replaceRow]
    · simp [replaceRow,e]
  by_cases e' : i = j
  · subst i; simp [replaceRow,e]
  simp [replaceRow,e,e']

theorem num_at (e : A.Place → ℕ) : (num A univ e).factorization j.val = e j := by
  let s := univ.erase j
  have hj : j ∉ s := by simp [s]
  have hp := in_support A _ j.property
  have hn : 0 < num A s e := prod_pos fun i _ => pow_pos (in_support A _ i.property).pos _
  have he : num A univ e = j.val ^ e j * num A s e :=
    (mul_prod_erase _ (fun i : A.Place => i.val ^ e i) (mem_univ j)).symm
  rw [he,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hn.ne',Finsupp.add_apply,
    hp.factorization_pow,Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp (outside A hj e)),add_zero]

def liftRow (A : Box) (c : ℝ) (g : A.Place → ℕ → ℝ) (n : ℕ) :=
  c * ∏ i, g i (n.factorization i.val)

theorem lift_factors (A : Box) (c : ℝ) (g : A.Place → ℕ → ℝ) :
    Factors A univ (liftRow A c g) c g := by
  intro e
  simp only [liftRow,num_at]

def Decomposes (A : Box) (f : ℕ → ℝ) (c : ℝ) (g h : A.Place → ℕ → ℝ) :=
  ∀ e, f (num A univ e) =
    ∑ j, log (A.p j) * liftRow A c (replaceRow j g h) (num A univ e)

theorem initial_log (A : Box) : Decomposes A (logPiece A.J) (4*cq A.J.D)
    (initial A) (derivativeRow (A := A)) := by
  intro e
  have he : log (num A univ e : ℝ) = ∑ j, (e j:ℝ)*log (A.p j) := by
    rw [num,Nat.cast_prod,log_prod _ _ (fun i _ => by
      exact_mod_cast (pow_ne_zero (e i) (in_support A _ i.property).ne_zero))]
    simp [log_pow,Box.p]
  rw [logPiece,slope_factors A univ e,he,Finset.sum_div,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [lift_factors,replaceRow,← mul_prod_erase _ (fun j => initial A j (e j)) (mem_univ i),
    ← mul_prod_erase _ (fun j => Function.update (initial A) i (derivativeRow i) j (e j)) (mem_univ i),
    Function.update_self,derivativeRow]
  have hv : (∏ j ∈ univ.erase i, Function.update (initial A) i (derivativeRow i) j (e j)) =
      ∏ j ∈ univ.erase i, initial A j (e j) := prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [hv]
  ring

variable {f : ℕ → ℝ} {c : ℝ}

def remainder (A : Box) (f : ℕ → ℝ) (c : ℝ) (g h : A.Place → ℕ → ℝ) :=
  f - ∑ j, log (A.p j) • liftRow A c (replaceRow j g h)

theorem null_row (hf : Decomposes A f c g h) :
    Factors A univ (remainder A f c g h) 0 g := by
  intro e
  simp only [remainder,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hf e,
    sub_self,zero_mul]

theorem log_hit (hf : Decomposes A f c g h) :
    Decomposes A (hit j.val f) c (Function.update g j (nextRow (g j)))
      (Function.update h j (nextRow (h j))) := by
  intro e
  have hz := hit_factors (null_row hf) j e
  rw [zero_mul] at hz
  have he (i : A.Place) := hit_factors (lift_factors A c (replaceRow i g h)) j e
  have hu (i : A.Place) :
      hit j.val (liftRow A c (replaceRow i g h)) (num A univ e) =
        liftRow A c (replaceRow i (Function.update g j (nextRow (g j)))
          (Function.update h j (nextRow (h j)))) (num A univ e) := by
    rw [he i,update_replace,lift_factors]
  simp_rw [← hu]
  simp only [hit,remainder,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hz ⊢
  split at hz <;> rename_i ht
  · simp only [if_pos ht,mul_add,sum_add_distrib]; linarith
  · simp only [if_neg ht,add_zero]; linarith

def logForm (A : Box) (g h : A.Place → ℕ → ℝ) (j : A.Place) :=
  Squarefree.form (changed A (replaceRow j g h)) (cut A.p A.X) (cut A.p A.X)

theorem log_tensor (hf : Decomposes A f c g h) :
    evaluate A f = c * ∑ j, log (A.p j) * logForm A g h j := by
  have hz : evaluate A (remainder A f c g h) = 0 := (tensor_identity (null_row hf)).trans (zero_mul _)
  rw [remainder,map_sub,map_sum,sub_eq_zero] at hz
  rw [hz,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,mul_left_comm c]
  exact congrArg (log (A.p i) * ·) (tensor_identity (lift_factors A c (replaceRow i g h)))

end QuadraticTwists.Arithmetic.Joint.Offset
