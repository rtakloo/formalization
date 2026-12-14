import QuadraticTwists.DetectorIndex
import QuadraticTwists.DetectorGram

/-! # Reduction of the detector second moment (14.2) to scalar sums -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint
open Filter Topology Real Finset Sieve Projection TraceError
open scoped Classical

namespace DetectorIndex

theorem expand_pair (F : Population) (s : ℕ) (S : Finset Ix) (u v : Ix → ℝ) :
    mean F (fun i => eigen F i s *
      ((∑ a ∈ S, u a * eigen F i (idx a)) * (∑ b ∈ S, v b * eigen F i (idx b)))) =
    ∑ a ∈ S, ∑ b ∈ S, u a * v b *
      mean F (fun i => eigen F i s * (eigen F i (idx a) * eigen F i (idx b))) := by
  unfold mean
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => by ring

theorem collapse (X : ℝ) (s : ℕ) (u v : Ix → ℝ) :
    (∑ a ∈ active X, ∑ b ∈ active X,
      u a * v b * (if s = 1 ∧ idx a = idx b then 1 else 0)) =
    if s = 1 then ∑ a ∈ active X, u a * v a else 0 := by
  by_cases h : s = 1
  · rw [if_pos h]
    refine sum_congr rfl fun a ha => ?_
    rw [sum_eq_single_of_mem a ha]
    · rw [if_pos ⟨h,rfl⟩,mul_one]
    intro b hb hne
    rw [if_neg (fun he => hne (injective X hb ha he.2.symm)),mul_zero]
  · simp [h]

theorem sum_error (X : ℝ) (hX : 1 < X) (D E : Twist) (s : ℕ) (F : Population)
    {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ a ∈ active X, ∀ b ∈ active X,
      |mean F (fun i => eigen F i s * (eigen F i (idx a) * eigen F i (idx b))) -
        (if s = 1 ∧ idx a = idx b then 1 else 0)| ≤ ε) :
    |mean F (fun i => eigen F i s *
      ((∑ a ∈ active X, factorAt X D a * eigen F i (idx a)) *
        (∑ b ∈ active X, factorAt X E b * eigen F i (idx b)))) -
      (if s = 1 then ∑ a ∈ active X, factorAt X D a * factorAt X E a else 0)| ≤
        X^2 * (X^2 * ε) := by
  rw [expand_pair,← collapse,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (b := ∑ _a ∈ active X, ∑ _b ∈ active X, ε) (sum_le_sum ?_) ?_
  · intro a ha
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun b hb => ?_
    rw [← mul_sub,abs_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (mul_le_one₀ (factor_bound D ha) (abs_nonneg _) (factor_bound E hb))).trans
      (h a ha b hb)
  · simp only [sum_const,nsmul_eq_mul]
    exact mul_le_mul (count hX) (mul_le_mul_of_nonneg_right (count hX) hε)
      (by positivity) (sq_nonneg _)

end DetectorIndex

open DetectorIndex

variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

/-- A single threshold works for all twists at a given fixed test.
The cost of summing the uniform Gram error is at most X⁴. -/
theorem detector_second_bound (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (s : ℕ) (hs : 0 < s) :
    ∃ K₀ : ℝ, ∀ J : Instance, K₀ ≤ K J → ∀ D E : Twist,
      |mean J.F (fun i => eigen J.F i s * (UAt J D i * UAt J E i)) -
        (if s = 1 then scalar J D E else 0)| ≤ K J ^ (-(8:ℝ)) := by
  obtain ⟨K₁,h₁⟩ := detector_gram H hh s hs
  have hθ : 0 < dl.a := by linarith only [dl.pos,dl.lt]
  have ht := (tendsto_rpow_atTop (show (0:ℝ) < 1/100 by norm_num)).comp
    (tendsto_rpow_atTop hθ)
  obtain ⟨K₂,h₂⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_atTop (s:ℝ)))
  refine ⟨max K₁ K₂,?_⟩
  intro J hk D E
  obtain ⟨hg,hs'⟩ := max_le_iff.mp hk
  have hK := weight_gt J
  have hp := zero_lt_one.trans hK
  have hX := one_lt_rpow hK hθ
  have hsx : (s:ℝ) < (K J ^ dl.a) ^ (1/100:ℝ) := h₂ _ hs'
  have hle : K J ^ dl.a ≤ K J := by
    simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_le hK.le (show dl.a ≤ 1 by linarith only [dl.pos,dl.lt])
  simp_rw [detector_expansion,scalar_expansion]
  apply (sum_error _ hX D E s J.F (ε := K J ^ (-(12:ℝ))) (by positivity) ?_).trans
  · calc
      _ ≤ (K J)^2 * ((K J)^2 * K J ^ (-(12:ℝ))) := by gcongr
      _ = _ := by
        rw [← Real.rpow_natCast,← Real.rpow_add hp,← Real.rpow_add hp]
        norm_num
  · intro a ha b hb
    exact h₁ J hg _ _ (range_bound hX ha).1 (range_bound hX hb).1
      (range_bound hX ha).2 (range_bound hX hb).2
      (DetectorIndex.coprime hX hs hsx ha) (DetectorIndex.coprime hX hs hsx hb)

/-- Equation (14.2) up to the two explicit scalar prime sums. -/
theorem detector_second (J : ℕ → Instance) (D E : ℕ → Twist)
    (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) (s : ℕ) (hs : 0 < s) :
    Tendsto (fun k => mean (J k).F (fun i => eigen (J k).F i s *
      (UAt (J k) (D k) i * UAt (J k) (E k) i)) -
      if s = 1 then scalar (J k) (D k) (E k) else 0) atTop (𝓝 0) := by
  obtain ⟨K₀,h⟩ := detector_second_bound H hh s hs
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _
    ((tendsto_rpow_neg_atTop (show (0:ℝ) < 8 by norm_num)).comp hw)
  filter_upwards [hw.eventually (eventually_ge_atTop K₀)] with k hk
  exact h (J k) hk (D k) (E k)

end QuadraticTwists.Arithmetic.Joint
