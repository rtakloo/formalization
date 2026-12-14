import QuadraticTwists.DetectorWindow
import QuadraticTwists.MixedIdentity
import Mathlib.NumberTheory.VonMangoldt

/-! # Removing higher prime powers from the character sum in §14 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.MixedCharacter
open Finset Real Sieve
open scoped Classical

def weightedLambda (R : Pair) (n : ℕ) :=
  MixedDiagonal.ψ R n / (n:ℝ) * ArithmeticFunction.vonMangoldt n

theorem weightedLambda_prime (R : Pair) {p : ℕ} (hp : p.Prime) :
    weightedLambda R p = Joint.wt R.D₁ R.D₂ p * Real.log (p:ℝ) := by
  rw [weightedLambda,Joint.wt,mixed_alpha_psi,ArithmeticFunction.vonMangoldt_apply_prime hp]

/-- A summable product majorant, including the prime two. -/
theorem weightedLambda_power (R : Pair) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    |weightedLambda R (p^(2+k))| ≤
      (2 * (1/(p:ℝ)^(3/2:ℝ))) * (1/2:ℝ)^k := by
  have ht : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0 < (p:ℝ) := by positivity
  have hl : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by linarith)
  have hh := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hpos)
  rw [Real.log_sqrt hpos.le] at hh
  have he : (p:ℝ)^(3/2:ℝ) = p * √(p:ℝ) := by
    rw [Real.sqrt_eq_rpow,show (3/2:ℝ) = 1 + 1/2 by norm_num,
      Real.rpow_add hpos,Real.rpow_one]
  have hbase : Real.log (p:ℝ) / (p:ℝ)^2 ≤ 2 * (1/(p:ℝ)^(3/2:ℝ)) := by
    apply (div_le_div_of_nonneg_right (show Real.log p ≤ 2*√(p:ℝ) by linarith) (sq_nonneg _)).trans_eq
    rw [he]
    have hf := Real.sqrt_pos_of_pos hpos
    field_simp
    nlinarith only [Real.sq_sqrt hpos.le]
  rw [weightedLambda,ArithmeticFunction.vonMangoldt_apply_pow (by omega : 2+k ≠ 0),
    ArithmeticFunction.vonMangoldt_apply_prime hp,abs_mul,abs_div,
    abs_of_nonneg hl,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ ((p^(2+k):ℕ):ℝ))]
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (point_bound R _) (Nat.cast_nonneg _)) hl).trans ?_
  rw [Nat.cast_pow,pow_add]
  calc
    _ = Real.log p / (p:ℝ)^2 * (1/(p:ℝ))^k := by rw [div_pow,one_pow]; ring
    _ ≤ _ := mul_le_mul hbase (pow_le_pow_left₀ (by positivity)
      (one_div_le_one_div_of_le (by norm_num) ht) _) (by positivity) (by positivity)

/-- Each nonprime contributing to the sum has a representative
in the finite rectangle. Its exponent is bounded by the cutoff. -/
theorem higher_power_cover (x : ℝ) :
    ((MixedSeries.cut x \ primes x).filter IsPrimePow) ⊆
      ((primes x ×ˢ range ⌊x⌋₊).image fun z => z.1^(2+z.2)) := by
  intro n hn
  obtain ⟨hm,hh⟩ := mem_filter.mp hn
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hh
  obtain ⟨hi,ho⟩ := mem_sdiff.mp hm
  have hx := (mem_Icc.mp hi).2
  have hp' : p ∈ primes x :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_self_pow hk.ne' p).trans hx)),hp⟩
  have hk' : k ≠ 1 := by
    intro he
    rw [he,pow_one] at ho
    exact ho hp'
  have hb : k < ⌊x⌋₊ := (Nat.lt_pow_self hp.one_lt).trans_le hx
  exact mem_image.mpr ⟨(p,k-2),mem_product.mpr ⟨hp',mem_range.mpr (by omega)⟩,
    by dsimp only; rw [show 2+(k-2) = k by omega]⟩

theorem half_power_sum (n : ℕ) : ∑ i ∈ range n, (1/2:ℝ)^i ≤ 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ,← sum_mul,pow_zero]
    linarith

theorem weightedLambda_rectangle (R : Pair) (x : ℝ) :
    (∑ z ∈ primes x ×ˢ range ⌊x⌋₊, |weightedLambda R (z.1^(2+z.2))|) ≤
      4 * ∑' n : ℕ, 1 / (n:ℝ)^(3/2:ℝ) := by
  have hs := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)).sum_le_tsum
    (primes x) (fun _ _ => by positivity)
  rw [sum_product]
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 4))
  rw [Finset.mul_sum]
  refine sum_le_sum fun p hp => ?_
  apply (sum_le_sum fun k (_ : k ∈ range ⌊x⌋₊) =>
    weightedLambda_power R (mem_filter.mp hp).2 k).trans
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (half_power_sum _)
    (by positivity : 0 ≤ 2 * (1/(p:ℝ)^(3/2:ℝ)))).trans_eq (by ring)

/-- Uniform removal of the prime powers of exponent at least two.
The bound does not depend on either twist. -/
theorem remove_powers (R : Pair) : ∃ B : ℝ, ∀ x : ℝ, 1 ≤ x →
    |(∑ n ∈ MixedSeries.cut x, MixedDiagonal.ψ R n / (n:ℝ) * ArithmeticFunction.vonMangoldt n) -
      (∑ p ∈ primes x, Joint.wt R.D₁ R.D₂ p * Real.log (p:ℝ))| ≤ B := by
  refine ⟨4 * ∑' n : ℕ, 1 / (n:ℝ)^(3/2:ℝ),?_⟩
  intro x _
  have hsub : primes x ⊆ MixedSeries.cut x := by
    intro p hp
    obtain ⟨hr,hp⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨hp.pos,Nat.le_of_lt_succ (mem_range.mp hr)⟩
  have hp : (∑ p ∈ primes x, Joint.wt R.D₁ R.D₂ p * Real.log (p:ℝ)) =
      ∑ p ∈ primes x, weightedLambda R p :=
    sum_congr rfl fun p h => (weightedLambda_prime R (mem_filter.mp h).2).symm
  change |(∑ n ∈ MixedSeries.cut x, weightedLambda R n) - _| ≤ _
  rw [hp,← sum_sdiff hsub,add_sub_cancel_right]
  have hf : ∑ n ∈ (MixedSeries.cut x \ primes x).filter IsPrimePow, weightedLambda R n =
      ∑ n ∈ MixedSeries.cut x \ primes x, weightedLambda R n := by
    apply sum_subset (filter_subset _ _)
    intro n hn ho
    have he : ¬IsPrimePow n := fun h => ho (mem_filter.mpr ⟨hn,h⟩)
    rw [weightedLambda,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr he,mul_zero]
  rw [← hf]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum_of_subset_of_nonneg (higher_power_cover x)
    (fun _ _ _ => abs_nonneg _)).trans
  exact (sum_image_le_of_nonneg fun _ _ => abs_nonneg _).trans (weightedLambda_rectangle R x)

end QuadraticTwists.Arithmetic.MixedCharacter
