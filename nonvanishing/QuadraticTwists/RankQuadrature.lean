import QuadraticTwists.SimpleZeroLength
import QuadraticTwists.WindowParts
import QuadraticTwists.MovingBand

/-! # Atomic quadrature with endpoint atoms for the coefficient limits in §21 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve Real Filter Topology MeasureTheory Squarefree
open scoped Classical Interval

def primeSum (B : Box) (f : ℝ → ℝ) :=
  ∑ p : B.Place, (log (B.p p) / T B.J / (B.p p - 1)) * f (log (B.p p) / T B.J)

def commonSum (B : Box) (f : ℝ → ℝ) :=
  ∑ d : Divisor B.Place, (Squarefree.weight B.p d * cut B.p B.X d / (B.c*T B.J)) *
    f (log (index B.p d)/T B.J)

structure Atoms where
  ι : Type
  [finite : Fintype ι]
  u : ι → ℝ
  w : ι → ℝ

attribute [instance] Atoms.finite

namespace Atoms
def eval (A : Atoms) (f : ℝ → ℝ) := ∑ i, A.w i * f (A.u i)
def cdf (A : Atoms) (t : ℝ) := ∑ i, if A.u i ≤ t then A.w i else 0
def On (A : Atoms) (a : ℝ) :=
  ∀ i, 0 ≤ A.w i ∧ (A.w i ≠ 0 → A.u i ∈ Set.Icc 0 a)

variable {A : Atoms} {a : ℝ}

theorem mass (h : A.On a) : A.cdf a = ∑ i, A.w i := by
  unfold cdf
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hw : A.w i = 0
  · simp [hw]
  · rw [if_pos ((h i).2 hw).2]

theorem integrable (A : Atoms) (a : ℝ) : IntervalIntegrable A.cdf volume 0 a := by
  have h := IntervalIntegrable.sum Finset.univ
    (fun i (_ : i ∈ Finset.univ) => jump_integrable 0 a (A.u i) (A.w i))
  convert h using 1
  funext t
  rw [cdf,Finset.sum_apply]

theorem abel (ha : 0 < a) (h : A.On a) {f g : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g) :
    A.eval f = f a * A.cdf a - ∫ t in (0:ℝ)..a, g t * A.cdf t := by
  let v (i : A.ι) (t : ℝ) := g t * (if A.u i ≤ t then A.w i else 0)
  have hi : ∀ i ∈ Finset.univ, IntervalIntegrable (v i) volume 0 a :=
    fun i _ => (jump_integrable _ _ _ _).continuousOn_mul hg.continuousOn
  have he : (∫ t in (0:ℝ)..a, g t * A.cdf t) = ∑ i, ∫ t in (0:ℝ)..a, v i t := by
    rw [← intervalIntegral.integral_finset_sum hi]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [cdf,Finset.mul_sum]
  rw [he,cdf,Finset.mul_sum,← Finset.sum_sub_distrib,eval]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hj := jump_parts ha (fun t _ => hf t) hg.continuousOn (A.u i) (A.w i)
  dsimp only [v]
  by_cases hw : A.w i = 0
  · simp [hw]
  have hu := (h i).2 hw
  rcases hu.1.eq_or_lt with h₀|h₀
  · rw [← h₀] at hj ⊢
    simp only [lt_self_iff_false,false_and,if_false,le_refl,if_true,if_pos ha.le] at hj ⊢
    linarith
  · rw [if_pos ⟨h₀,hu.2⟩,if_neg (not_le.mpr h₀),mul_zero,sub_zero] at hj
    exact hj

theorem bound (ha : 0 < a) (h : A.On a) {f g : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    {C e : ℝ} (hc : 0 ≤ C)
    (h₁ : |f a| ≤ C) (h₂ : ∀ t ∈ Set.Icc 0 a, |g t| ≤ C)
    (hb : ∀ t ∈ Set.Icc 0 a, |A.cdf t - t| ≤ e) :
    |A.eval f - ∫ t in (0:ℝ)..a, f t| ≤ C * e * (1+a) := by
  have hft := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := f) (u' := g) (v := fun t : ℝ => t) (v' := fun _ => 1)
    (a := (0:ℝ)) (b := a) (fun t _ => hf t)
    (fun t _ => hasDerivAt_id' t) (hg.intervalIntegrable _ _) intervalIntegrable_const
  simp only [mul_one,mul_zero,sub_zero] at hft
  rw [abel ha h hf hg,hft,show ∀ u v x y : ℝ, u-v-(x-y)=(u-x)-(v-y) by intros; ring,← mul_sub]
  apply (abs_sub _ _).trans
  have hi := (A.integrable a).continuousOn_mul hg.continuousOn
  rw [← intervalIntegral.integral_sub hi ((hg.mul continuous_id').intervalIntegrable _ _)]
  have ht : ∀ t ∈ Ι (0:ℝ) a, ‖g t * A.cdf t - g t * t‖ ≤ C*e := by
    intro t ht
    rw [Set.uIoc_of_le ha.le] at ht
    have hs := Set.Ioc_subset_Icc_self ht
    rw [← mul_sub,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (h₂ t hs) (hb t hs) (abs_nonneg _) hc
  have hu := intervalIntegral.norm_integral_le_of_norm_le_const ht
  rw [Real.norm_eq_abs,sub_zero,abs_of_pos ha] at hu
  rw [abs_mul]
  exact (add_le_add (mul_le_mul h₁ (hb a ⟨ha.le,le_rfl⟩) (abs_nonneg _) hc) hu).trans_eq (by ring)

end Atoms
end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
