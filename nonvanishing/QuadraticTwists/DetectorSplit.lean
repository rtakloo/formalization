import QuadraticTwists.DetectorIndex
import QuadraticTwists.DetectorWindow
import QuadraticTwists.SecondStart

/-! # Exact scalar decomposition for the projected second moment

The two prime windows and three pair regions use the actual endpoint
conventions of (14.6). In particular the open diagonal of the triangular
region contributes no repeated prime.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint
open Finset Sieve Projection
open scoped Classical

namespace DetectorSplit

theorem single (t c : ℝ) :
    (if 1/100 ≤ t ∧ t ≤ 3/2 then c * b₁ t ^ 2 else 0) =
      (if 1/100 ≤ t ∧ t ≤ 1 then c * t ^ 2 else 0) +
      (if 1 < t ∧ t ≤ 3/2 then c * t ^ 0 else 0) := by
  rcases le_or_gt t 1 with h|h
  · simp [-one_div,b₁,min_eq_left h,h,not_lt.mpr h,show t ≤ 3/2 by linarith]
  · simp [-one_div,b₁,min_eq_right h.le,h,not_le.mpr h,show 1/100 ≤ t by linarith]

theorem double (t u c : ℝ) :
    (if Region t u then c * b₂ t u ^ 2 else 0) =
      (if (1/2 < t ∧ t ≤ 1) ∧ (1/2 < u ∧ u ≤ 1) then
        if t < u then c * (t+u-1)^2 else 0 else 0) +
      (if (1/100 ≤ t ∧ t ≤ 1/2) ∧ (1 < u ∧ u ≤ 3/2) then c * t^2 else 0) +
      (if (1/4 < t ∧ t ≤ 1/2) ∧ (3/4 < u ∧ u ≤ 1) then c * (t+u-1)^2 else 0) := by
  by_cases h : Region t u
  · rw [if_pos h]
    rcases h with ⟨ht,hu,hv⟩|⟨ht,hu,hv,hw⟩|⟨ht,hu,hv,hw⟩
    · simp [-one_div,ht,hu,hv,ht.trans hu,hu.le.trans hv,not_le.mpr ht,
        b₂_overlap (hu.le.trans hv) hv (by linarith)]
    · simp [-one_div,ht,hu,hv,hw,not_lt.mpr hu,not_le.mpr hv,
        b₂_separated (t := t) (u := u) (by linarith) (by linarith) hv.le]
    · simp [-one_div,ht,hu,hv,hw,not_lt.mpr hu,not_lt.mpr hw,
        b₂_overlap (t := t) (u := u) (by linarith) hw (by linarith)]
  · have h₂ : ¬((1/100 ≤ t ∧ t ≤ 1/2) ∧ (1 < u ∧ u ≤ 3/2)) :=
      fun ht => h (.inr (.inl ⟨ht.1.1,ht.1.2,ht.2⟩))
    have h₃ : ¬((1/4 < t ∧ t ≤ 1/2) ∧ (3/4 < u ∧ u ≤ 1)) :=
      fun ht => h (.inr (.inr ⟨ht.1.1,ht.1.2,ht.2⟩))
    rw [if_neg h,if_neg h₂,if_neg h₃,add_zero,add_zero]
    split
    · rename_i ht
      rw [if_neg (fun hu => h (.inl ⟨ht.1.1,hu,ht.2.2⟩))]
    · rfl

theorem rectangle (S : Finset ℕ) (A B : ℕ → Prop) [DecidablePred A] [DecidablePred B]
    (f : ℕ → ℕ → ℝ) :
    (∑ p ∈ S.filter A, ∑ r ∈ S.filter B, f p r) =
      ∑ p ∈ S, ∑ r ∈ S, if A p ∧ B r then f p r else 0 := by
  rw [sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : A p <;> simp [hp,sum_filter]

theorem prime_part (X : ℝ) (D E : Twist) :
    (∑ p ∈ primes (X^2), if 1/100 ≤ time X p ∧ time X p ≤ 3/2
      then alpha D p * alpha E p * b₁ (time X p)^2 else 0) =
      wm X D E (I01 X) 2 + wm X D E (I2 X) 0 := by
  simp only [wm,I01,I2,window,wt,sum_filter,if_true,Bool.false_eq_true,if_false]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => single _ _

theorem pair_part (X : ℝ) (D E : Twist) :
    (∑ p ∈ primes (X^2), ∑ r ∈ primes (X^2),
      if Region (time X p) (time X r)
      then alpha D (p*r) * alpha E (p*r) * b₂ (time X p) (time X r)^2 else 0) =
      triSum X D E + rectLeft X D E (I0 X) (I2 X) + rectSum X D E (I3 X) (I4 X) := by
  simp only [triSum,rectLeft,rectSum,I0,I1,I2,I3,I4,window,rectangle,
    if_true,Bool.false_eq_true,if_false]
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [SecondStart.alpha_mul,SecondStart.alpha_mul,mul_mul_mul_comm]
  exact double (time X p) (time X r) (wt D E p * wt D E r)

end DetectorSplit

variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

/-- The scalar is the sum of the two prime windows, the ordered triangle
and the two rectangular semiprime regions, with fixed endpoint choices. -/
theorem scalar_split (J : Instance) (D E : Twist) :
    let X := K J ^ dl.a
    scalar J D E = wm X D E (I01 X) 2 + wm X D E (I2 X) 0 +
      triSum X D E + rectLeft X D E (I0 X) (I2 X) + rectSum X D E (I3 X) (I4 X) := by
  intro X
  unfold scalar
  dsimp only
  rw [DetectorSplit.prime_part,DetectorSplit.pair_part]
  simp only [add_assoc,X]

end QuadraticTwists.Arithmetic.Joint
