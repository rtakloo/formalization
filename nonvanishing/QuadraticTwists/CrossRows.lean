import QuadraticTwists.CrossUniform

/-! # Absolute costs at visited primes in the mixed Hecke walk -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Cross
open Finset Real Sieve HarmonicBox TraceError Squarefree DetectorIndex
open Offset (Small nextRow next_size revisit root_ge inv_bound join_bound rowSum charge
  absolute total)
open scoped Classical

variable {A : Box} (R : Pair) (j : A.Place)

theorem alpha_root (D : Twist) : |alpha D j.val| * √(A.p j) ≤ 1 := by
  have hp := zero_lt_one.trans (A.prime_gt j)
  rw [alpha,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  change _ / √(A.p j) * √(A.p j) ≤ _
  rw [div_mul_cancel₀ _ (sqrt_pos.mpr hp).ne']
  exact (Complex.abs_re_le_norm _).trans (D.χ.norm_le_one _)

theorem start_bound (k : ℕ) : |start R A j k| ≤ 1 * ((k:ℝ)+1) := by
  have hp := in_support A _ j.property
  induction k with
  | zero => simp [start,crossCoeff_one]
  | succ k ih =>
    unfold start at *
    rw [crossCoeff_succ _ _ hp]
    have hd := alpha_le_one R.D₂ (pow_pos hp.pos (k+1))
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _)
      (alpha_le_one _ hp.pos)).trans ih) hd).trans_eq (by push_cast; ring)

theorem first_visit : Small j (nextRow (start R A j)) (3 / √(A.p j)) := by
  have hp := zero_lt_one.trans_le (root_ge j)
  refine ⟨by positivity,?_,?_⟩
  · simp only [nextRow,if_true,add_zero,start,zero_add,pow_one,
      crossCoeff_prime _ _ (in_support A _ j.property)]
    apply (le_div_iff₀ hp).mpr
    apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) hp.le).trans
    linarith [alpha_root j R.D₁,alpha_root j R.D₂]
  · intro r
    rw [div_mul_cancel₀ _ hp.ne']
    simpa using next_size _ zero_le_one (start_bound R j) r

theorem marked_row (g : A.Place → ℕ → ℝ) {w : ℝ} (h : Small j (g j) w)
    (a : Bool) : rowSum (changed R A g j) a ≤ 128*w := by
  obtain ⟨hw,hz,hh⟩ := h
  have ht := alpha_le_one R.D₂ (in_support A _ j.property).pos
  have hm (D : Twist) (r : ℕ) : |alpha D j.val| * |g j r| ≤ w*((r:ℝ)+1) := by
    apply (mul_le_mul_of_nonneg_left (hh r) (abs_nonneg _)).trans
    calc
      _ = (|alpha D j.val| * √(A.p j)) * (w*((r:ℝ)+1)) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (alpha_root j D)
  have hb (a b : Bool) : |blocks R A g j a b| ≤ 4*w := by
    cases a <;> cases b <;> simp only [blocks,block,abs_mul]
    · linarith
    · have := hm R.D₂ 1; norm_num at this; linarith
    · have := hm R.D₁ 1; norm_num at this; linarith
    · apply (mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) ht)
        (abs_add_le _ _) (abs_nonneg _) (abs_nonneg _)).trans
      rw [mul_add]
      have h2 := hm R.D₁ 2
      have h0 := hm R.D₁ 0
      norm_num at h2 h0
      linarith
  have hv := join_bound (transpose (inv (A.p j))) _
    (fun a b => inv_bound j b a) (join_bound _ _ hb (inv_bound j))
  rw [rowSum,Fintype.sum_bool,changed]
  linarith [hv a true,hv a false]

def Budget (g : ℕ → ℝ) (w : ℝ) (T : Finset ℕ) :=
  if j.val ∈ T then Small j g (w/256) else g = start R A j ∧ w = 1

variable {g : A.Place → ℕ → ℝ} {w : A.Place → ℝ} {T : Finset ℕ}

theorem budget_pos (h : Budget R j (g j) (w j) T) : 0 ≤ w j := by
  unfold Budget at h
  split at h
  · linarith [h.1]
  · rw [h.2]; norm_num

theorem update_budget (h : ∀ i, Budget R i (g i) (w i) T) :
    ∀ i, Budget R i ((Function.update g j (nextRow (g j))) i)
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
      exact first_visit R j
  · have hn : i.val ≠ j.val := fun e => he (Subtype.ext e)
    simpa only [Budget,Function.update_of_ne he,mem_insert,hn,false_or] using h i

end QuadraticTwists.Arithmetic.Joint.Cross
