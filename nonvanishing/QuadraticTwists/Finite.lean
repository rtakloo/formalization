import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Weighted inequalities for §§13, 15 and 20
A finite population and nonnegative weights. No independence or sign
constraint on the random variables is implicit. -/
open Finset Real
noncomputable section
namespace QuadraticTwists

structure Law (n : ℕ) where
  w : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

namespace Law
variable {n : ℕ} (μ : Law n) (s : Finset (Fin n))

def mass : ℝ := ∑ i ∈ s, μ.w i
def avg (f : Fin n → ℝ) : ℝ := ∑ i, μ.w i * f i
def sq (f : Fin n → ℝ) : ℝ := ∑ i ∈ s, μ.w i * f i ^ 2
def norm (f : Fin n → ℝ) : ℝ := √(μ.sq s f)
def moment (k : ℕ) (f : Fin n → ℝ) : ℝ := μ.avg fun i => |f i| ^ k

theorem mass_nonneg : 0 ≤ μ.mass s :=
  sum_nonneg fun i _ => μ.nonneg i

theorem mass_mono {s t : Finset (Fin n)} (h : s ⊆ t) : μ.mass s ≤ μ.mass t :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => μ.nonneg i

theorem mass_le_one : μ.mass s ≤ 1 :=
  (μ.mass_mono (subset_univ s)).trans_eq μ.total

variable (f g : Fin n → ℝ)

theorem sq_nonneg' : 0 ≤ μ.sq s f :=
  sum_nonneg fun i _ => mul_nonneg (μ.nonneg i) (sq_nonneg _)

theorem norm_nonneg : 0 ≤ μ.norm s f := sqrt_nonneg _

theorem norm_sq : μ.norm s f ^ 2 = μ.sq s f :=
  sq_sqrt (μ.sq_nonneg' s f)

theorem norm_le_full : μ.norm s f ≤ μ.norm univ f :=
  sqrt_le_sqrt <| sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun i _ _ => mul_nonneg (μ.nonneg i) (sq_nonneg _))

theorem moment_nonneg (k : ℕ) : 0 ≤ μ.moment k f :=
  by unfold moment avg; exact sum_nonneg fun i _ => mul_nonneg (μ.nonneg i) (pow_nonneg (abs_nonneg _) k)

theorem restricted_moment_le (k : ℕ) :
    ∑ i ∈ s, μ.w i * |f i| ^ k ≤ μ.moment k f :=
  sum_le_sum_of_subset_of_nonneg (subset_univ s)
    fun i _ _ => mul_nonneg (μ.nonneg i) (pow_nonneg (abs_nonneg _) _)

theorem cross_sq :
    (∑ i ∈ s, μ.w i * (f i * g i)) ^ 2 ≤ μ.sq s f * μ.sq s g := by
  apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · exact fun i _ => mul_nonneg (μ.nonneg i) (sq_nonneg _)
  · exact fun i _ => mul_nonneg (μ.nonneg i) (sq_nonneg _)
  · intros; ring

theorem norm_triangle :
    μ.norm s (fun i => f i + g i) ≤ μ.norm s f + μ.norm s g := by
  have cross : ∑ i ∈ s, μ.w i * (f i * g i) ≤ μ.norm s f * μ.norm s g := by
    have h := le_sqrt_of_sq_le (μ.cross_sq s f g)
    rw [Real.sqrt_mul (μ.sq_nonneg' s f)] at h
    exact h
  apply sqrt_le_iff.mpr
  refine ⟨add_nonneg (μ.norm_nonneg s f) (μ.norm_nonneg s g), ?_⟩
  rw [add_sq, μ.norm_sq, μ.norm_sq]
  calc
    _ = μ.sq s f + 2 * (∑ i ∈ s, μ.w i * (f i * g i)) + μ.sq s g := by
      unfold sq
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by linarith only [cross]

theorem norm_const_two : μ.norm s (fun _ => 2) = 2 * √(μ.mass s) := by
  have he : μ.sq s (fun _ => 2) = (2:ℝ)^2 * μ.mass s := by
    unfold mass sq
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i _ => mul_comm _ _
  unfold norm
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

theorem abs_avg_sq :
    (∑ i ∈ s, μ.w i * |f i|) ^ 2 ≤ μ.mass s * μ.sq s f := by
  apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · exact fun i _ => μ.nonneg i
  · exact fun i _ => mul_nonneg (μ.nonneg i) (sq_nonneg _)
  · intro i _
    rw [mul_pow, sq_abs]
    ring

theorem abs_avg_le : (∑ i, μ.w i * |f i|) ≤ μ.norm univ f := by
  have h := μ.abs_avg_sq univ f
  have h1 : μ.mass univ = 1 := μ.total
  rw [h1, one_mul] at h
  exact le_sqrt_of_sq_le h


/-- Restricted Hölder, with no division by the mass of the event. -/
theorem cube_sq : μ.sq s f ^ 3 ≤ μ.mass s * μ.moment 3 f ^ 2 := by
  let A := ∑ i ∈ s, μ.w i * |f i|
  have hA : 0 ≤ A := sum_nonneg fun i _ => mul_nonneg (μ.nonneg i) (abs_nonneg _)
  have hB := μ.sq_nonneg' s f
  have h : μ.sq s f ^ 2 ≤ A * μ.moment 3 f := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (μ.restricted_moment_le s f 3) hA)
    apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
    · exact fun i _ => mul_nonneg (μ.nonneg i) (abs_nonneg _)
    · exact fun i _ => mul_nonneg (μ.nonneg i) (pow_nonneg (abs_nonneg _) 3)
    · intro i _
      rw [← sq_abs (f i)]
      ring
  rcases hB.eq_or_lt with h0|hpos
  · rw [← h0, zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (μ.mass_nonneg s) (sq_nonneg _)
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = (μ.sq s f ^ 2) ^ 2 := by ring
    _ ≤ (A * μ.moment 3 f) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h 2
    _ = A ^ 2 * μ.moment 3 f ^ 2 := mul_pow _ _ _
    _ ≤ (μ.mass s * μ.sq s f) * μ.moment 3 f ^ 2 :=
      mul_le_mul_of_nonneg_right (μ.abs_avg_sq s f) (sq_nonneg _)
    _ = _ := by ring

theorem square_sq : μ.sq s f ^ 2 ≤ μ.mass s * μ.moment 4 f := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (μ.restricted_moment_le s f 4)
    (μ.mass_nonneg s))
  apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · exact fun i _ => μ.nonneg i
  · exact fun i _ => mul_nonneg (μ.nonneg i) (pow_nonneg (abs_nonneg _) 4)
  · intro i _
    rw [← sq_abs (f i)]
    ring

theorem norm_le_third {B : ℝ} (hB : 0 ≤ B) (hf : μ.moment 3 f ≤ B^3) :
    μ.norm s f ≤ B * (μ.mass s) ^ (1/6 : ℝ) := by
  have hp := μ.mass_nonneg s
  apply (pow_le_pow_iff_left₀ (μ.norm_nonneg s f)
    (mul_nonneg hB (Real.rpow_nonneg hp _)) (by decide : 6 ≠ 0)).mp
  calc
    _ = μ.sq s f ^ 3 := by rw [← μ.norm_sq]; ring
    _ ≤ _ := μ.cube_sq s f
    _ ≤ μ.mass s * (B^3)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (μ.moment_nonneg f 3) hf 2) hp
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hp]
      norm_num
      ring

theorem norm_le_fourth {B : ℝ} (hB : 0 ≤ B) (hf : μ.moment 4 f ≤ B^4) :
    μ.norm s f ≤ B * (μ.mass s) ^ (1/4 : ℝ) := by
  have hp := μ.mass_nonneg s
  apply (pow_le_pow_iff_left₀ (μ.norm_nonneg s f)
    (mul_nonneg hB (Real.rpow_nonneg hp _)) (by decide : 4 ≠ 0)).mp
  calc
    _ = μ.sq s f ^ 2 := by rw [← μ.norm_sq]; ring
    _ ≤ _ := μ.square_sq s f
    _ ≤ μ.mass s * B^4 := mul_le_mul_of_nonneg_left hf hp
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hp]
      norm_num
      ring

end Law
end QuadraticTwists
