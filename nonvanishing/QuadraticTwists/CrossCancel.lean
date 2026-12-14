import QuadraticTwists.CrossTensor

/-! # Both local corrections commute with the mixed Hecke walk -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Cross
open Finset Real Sieve HarmonicBox TraceError Squarefree
open Offset (Factors nextRow hit hit_factors vacuum total)
open scoped Classical

def removeRow (x : ℝ) (v : ℕ → ℝ) (k : ℕ) :=
  (1+x^2)*v k - x*nextRow v k

theorem remove_comm (x : ℝ) (v : ℕ → ℝ) :
    removeRow x (nextRow v) = nextRow (removeRow x v) := by
  funext k
  cases k <;> simp [removeRow,nextRow]; ring

theorem remove_pow (D : Twist) {p : ℕ} (hp : p.Prime) (f : ℕ → ℝ) :
    removeRow (alpha D p) (fun r => f (p^r)) = fun r => Sieve.act D p f (p^r) := by
  funext k
  cases k with
  | zero => simp [removeRow,nextRow,Sieve.act,hp.not_dvd_one]
  | succ k =>
    simp only [removeRow,nextRow,Sieve.act,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    rw [pow_succ' p (k+1),pow_succ' p k,if_pos (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ hp.pos]

variable {A : Box} (R : Pair) (j : A.Place)

def residual (v : ℕ → ℝ) (k : ℕ) :=
  removeRow (alpha R.D₂ j.val) (removeRow (alpha R.D₁ j.val) v) k /
    (1-alpha R.D₁ j.val * alpha R.D₂ j.val)

theorem denom_pos : 0 < 1-alpha R.D₁ j.val * alpha R.D₂ j.val := by
  have hp := A.prime_gt j
  have hp0 := zero_lt_one.trans hp
  rw [mixed_alpha_psi]
  apply sub_pos.mpr
  exact (div_lt_one hp0).mpr ((le_abs_self _).trans_lt
    ((MixedCharacter.point_bound R _).trans_lt hp))

theorem residual_initial : residual R j (start R A j) = vacuum := by
  have hp := in_support A _ j.property
  funext k
  unfold residual start
  rw [remove_pow R.D₁ hp,remove_pow R.D₂ hp]
  dsimp only
  rw [MixedCorrection.act_cross _ _ hp (pow_pos hp.pos _)]
  cases k with
  | zero =>
    rw [pow_zero,if_neg hp.not_dvd_one,crossCoeff_one,mul_one,div_self (denom_pos R j).ne']
    rfl
  | succ k => simp [dvd_pow_self j.val (Nat.succ_ne_zero k),vacuum]

theorem residual_comm (v : ℕ → ℝ) :
    residual R j (nextRow v) = nextRow (residual R j v) := by
  funext k
  simp only [residual,remove_comm]
  cases k <;> simp [nextRow,residual,add_div]

theorem hit_return {v : ℕ → ℝ} {g : A.Place → ℕ → ℝ}
    (hv : Factors A univ v 1 (fun i => residual R i (g i))) :
    Factors A univ (hit j.val v) 1
      (fun i => residual R i (Function.update g j (nextRow (g j)) i)) := by
  have he : (fun i => residual R i (Function.update g j (nextRow (g j)) i)) =
      Function.update (fun i => residual R i (g i)) j (nextRow (residual R j (g j))) := by
    funext i
    by_cases h : i = j
    · subst i; simp [residual_comm]
    · simp [h]
  rw [he]
  exact hit_factors hv j

theorem total_scale (h : Good R A) (g : A.Place → ℕ → ℝ) :
    total (changed R A g j) * MixedSeries.scale (A.p j) (MixedDiagonal.ψ R j.val) =
      residual R j (g j) 0 := by
  have hp0 := zero_lt_one.trans (A.prime_gt j)
  have hp1 := sub_pos.mpr (A.prime_gt j)
  rw [MixedSeries.scale,← mixed_local_sign R A,mul_div_cancel_left₀ _ hp0.ne',residual,
    ← mul_div_assoc]
  congr 1
  simp only [removeRow,h.left,h.right,nextRow,if_true,if_false,Nat.succ_ne_zero,
    Nat.add_sub_cancel,zero_add,add_zero]
  norm_num [total,changed,blocks,block,Fintype.sum_bool,join,transpose,inv]
  field_simp
  ring

theorem scale_pos : 0 < MixedSeries.scale (A.p j) (MixedDiagonal.ψ R j.val) := by
  have hp := A.prime_gt j
  have hp0 := zero_lt_one.trans hp
  rw [MixedSeries.scale,← mixed_local_sign R A,mul_div_cancel_left₀ _ hp0.ne']
  exact div_pos (pow_pos (sub_pos.mpr ((div_lt_one hp0).mpr hp)) _) (denom_pos R j)

theorem total_return (h : Good R A) (g : A.Place → ℕ → ℝ) :
    total (changed R A g j) =
      residual R j (g j) 0 * total (MixedSeries.entry (A.p j) (MixedDiagonal.ψ R j.val)) := by
  apply mul_right_cancel₀ (scale_pos R j).ne'
  rw [total_scale _ _ h,mul_assoc,← untouched h,total_scale _ _ h,residual_initial]
  simp [vacuum]

end QuadraticTwists.Arithmetic.Joint.Cross
