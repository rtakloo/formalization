import QuadraticTwists.WickBoundary

/-! # Comparing the sharp square tensor with Hecke return coefficients -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Offset
open Finset Real Sieve Squarefree
open scoped Classical

variable {A : Box} {g : A.Place → ℕ → ℝ} {w : A.Place → ℝ} {T : Finset ℕ}

def model (A : Box) (g : A.Place → ℕ → ℝ) (j : A.Place) :=
  Squarefree.diag (fun b => residual j (g j) 0 * mass (A.p j) b)

theorem model_total (j : A.Place) :
    total (model A g j) = total (changed A g j) := by
  rw [total_changed]
  simp [model,total,Fintype.sum_bool,Squarefree.diag,mass,mul_add]

theorem model_abs (j : A.Place) :
    total (absolute (model A g j)) ≤ total (absolute (changed A g j)) := by
  have he : total (absolute (model A g j)) = |total (changed A g j)| := by
    have hp := sub_pos.mpr (A.prime_gt j)
    rw [total_changed,abs_mul,abs_of_pos (by positivity : 0 < 1/(A.p j-1)+1)]
    simp [model,total,absolute,Fintype.sum_bool,Squarefree.diag,mass,abs_mul,
      abs_of_pos (inv_pos.mpr hp),mul_add]
  rw [he]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)

theorem admissible_changed (h : ∀ j, Budget j (g j) (w j) T) :
    Admissible T A (changed A g) w := by
  refine ⟨fun j => budget_pos j (h j),?_,?_⟩
  · intro j hj
    have hu := h j
    rw [Budget,if_neg hj] at hu
    exact ⟨by rw [← original j,changed,changed,blocks,blocks,hu.1],hu.2⟩
  · intro j hj
    have hu := h j
    rw [Budget,if_pos hj] at hu
    rw [total,Fintype.sum_bool]
    change rowSum (changed A g j) true + rowSum (changed A g j) false ≤ _
    linarith [marked_row j g hu true,marked_row j g hu false]

theorem admissible_model (h : ∀ j, Budget j (g j) (w j) T) :
    Admissible T A (model A g) w := by
  have hm := admissible_changed h
  refine ⟨hm.pos,?_,fun j hj => (model_abs j).trans (hm.onMark j hj)⟩
  intro j hj
  have hu := h j
  rw [Budget,if_neg hj] at hu
  exact ⟨by simp [model,hu.1,residual_initial,vacuum],hu.2⟩

theorem model_form (A : Box) (g : A.Place → ℕ → ℝ) :
    Squarefree.form (model A g) (cut A.p A.X) (cut A.p A.X) =
      (∏ j, residual j (g j) 0) * A.normalizer := by
  unfold model
  rw [diag_form,Box.normalizer,H,Finset.mul_sum]
  exact sum_congr rfl fun m _ => by rw [weight,prod_mul_distrib,mul_assoc]

def band (A : Box) (Y : ℝ) (d : ℕ) := A.normalizer - H A.p (cut A.p (A.X/Y^d))

theorem compare_form (h : ∀ j, Budget j (g j) (w j) T)
    {Y : ℝ} (hy : 1 ≤ Y) (ht : ∀ p ∈ T, (p:ℝ) ≤ Y) {d : ℕ} (hd : T.card ≤ d)
    (hx : Y^d ≤ A.X) :
    |Squarefree.form (changed A g) (cut A.p A.X) (cut A.p A.X) -
      (∏ j, residual j (g j) 0) * A.normalizer| ≤
      (∏ j, w j) * (2 * band A Y d) := by
  have hu := admissible_changed h
  have hv := admissible_model h
  have eq : (fun j => compress T j (changed A g j)) = fun j => compress T j (model A g j) := by
    funext j
    rw [compressed,compressed,model_total]
    by_cases hj : j.val ∈ T
    · simp [hj]
    rw [if_neg hj,if_neg hj,(hu.off j hj).1,(hv.off j hj).1]
  have h1 := freeze_error hu hy ht hd hx
  have h2 := freeze_error hv hy ht hd hx
  rw [freeze_form,eq] at h1
  rw [freeze_form,model_form] at h2
  unfold band
  exact (abs_sub_le _ _ _).trans ((add_le_add h1 ((abs_sub_comm _ _).le.trans h2)).trans_eq
    (by ring))

theorem return_at_one {v : ℕ → ℝ}
    (hv : Factors A univ v 1 (fun j => residual j (g j))) :
    v 1 = ∏ j, residual j (g j) 0 := by
  simpa [num] using hv (fun _ => 0)

theorem hit_return {v : ℕ → ℝ} (hv : Factors A univ v 1 (fun j => residual j (g j)))
    (j : A.Place) : Factors A univ (hit j.val v) 1
      (fun i => residual i (Function.update g j (nextRow (g j)) i)) := by
  have he : (fun i => residual i (Function.update g j (nextRow (g j)) i)) =
      Function.update (fun i => residual i (g i)) j (nextRow (residual j (g j))) := by
    funext i
    by_cases h : i = j
    · subst i; simp [residual_comm]
    · simp [h]
  rw [he]
  exact hit_factors hv j

end QuadraticTwists.Arithmetic.Joint.Offset
