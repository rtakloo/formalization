import QuadraticTwists.MixedPartial

/-! # A logarithmic prefix bound for the product character -/
noncomputable section
namespace QuadraticTwists.Arithmetic.MixedCharacter
open Finset Real MixedInput TraceError

/-- The two weights for b = 0 and b = 1 are decreasing. Their difference
is the logarithmic weight. -/
theorem character_weight_step {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (n : ℕ) :
    MixedInput.weight b (n+1) ≤ MixedInput.weight b n := by
  have hn := log_nonneg (by simp : 1 ≤ (n:ℝ)+1)
  have hu := (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp (increment n).2
  have hd := mul_le_mul_of_nonneg_left hu hb
  have hi := mul_nonneg hb hn
  unfold MixedInput.weight
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hd,hi,hb']

theorem character_weight_bound (R : Pair) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (N : ℕ) :
    |weighted (MixedDiagonal.ψ R) b N| ≤ period R := by
  let a := MixedInput.weight b
  let g := fun i : ℕ => MixedDiagonal.ψ R (i+1)
  have hp (n : ℕ) : 0 ≤ a n := by
    have hn := log_nonneg (by simp : 1 ≤ (n:ℝ)+1)
    unfold a MixedInput.weight
    positivity
  have hd (i : ℕ) : |a (i+1) - a i| = a i - a (i+1) := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (character_weight_step hb hb' i))]
  have hs (i : ℕ) : |∑ j ∈ range i, g j| ≤ period R := interval_bound R 1 i
  have he := Finset.sum_range_by_parts a g N
  simp only [smul_eq_mul] at he
  have he' : weighted (MixedDiagonal.ψ R) b N = ∑ i ∈ range N, a i * g i :=
    sum_congr rfl fun i _ => mul_comm _ _
  rw [he',he]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (hp _)]
  have hq : |∑ i ∈ range (N-1), (a (i+1)-a i)*(∑ j ∈ range (i+1),g j)| ≤
      (a 0-a (N-1))*period R := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [abs_mul]
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs (i+1)) (abs_nonneg _)).trans ?_
    simp_rw [hd]
    rw [← Finset.sum_mul,Finset.sum_range_sub']
  apply (add_le_add (mul_le_mul_of_nonneg_left (hs N) (hp _)) hq).trans
  rw [← add_mul,add_sub_cancel]
  simp [a,MixedInput.weight]

theorem log_bounded (R : Pair) :
    ∃ B : ℝ, ∀ x : ℝ, 1 ≤ x →
      |∑ n ∈ MixedSeries.cut x, MixedDiagonal.ψ R n / (n:ℝ) * Real.log (n:ℝ)| ≤ B := by
  refine ⟨period R + period R,fun x _ => ?_⟩
  change |MixedSeries.logPrefix (MixedDiagonal.ψ R) x| ≤ _
  rw [logarithmic]
  exact (abs_sub _ _).trans (add_le_add (character_weight_bound R zero_le_one le_rfl _)
    (character_weight_bound R le_rfl zero_le_one _))

end QuadraticTwists.Arithmetic.MixedCharacter
