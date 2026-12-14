import QuadraticTwists.CharacterLog
import QuadraticTwists.MixedFourier
import QuadraticTwists.MixedReciprocal
import Mathlib.NumberTheory.VonMangoldt
import Mathlib.Data.Nat.Choose.Bounds

/-! # The von Mangoldt sum of the product character in §14

A finite divisor reindexing and a Chebyshev estimate control the cost of
replacing each partial L-sum by its limit at one.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.MixedCharacter
open Finset Real MixedSeries MixedDiagonal TraceError
open scoped ArithmeticFunction.vonMangoldt

theorem mangoldt_coeff (i : ℕ) : MixedSeries.coeff Λ i = log (i:ℝ) := by
  rw [MixedSeries.coeff,cut,Nat.floor_natCast,← sum_filter,← ArithmeticFunction.vonMangoldt_sum,
    Nat.divisors,Nat.Ico_succ_right]

theorem log_identity (R : Pair) {x : ℝ} (_hx : 1 ≤ x) :
    (∑ n ∈ cut x, ψ R n / (n:ℝ) * log (n:ℝ)) =
      ∑ n ∈ cut x, ψ R n / (n:ℝ) * Λ n * summatory (ψ R) (x / n) := by
  refine Eq.trans (b := ∑ n ∈ cut x, MixedSeries.coeff Λ n * (ψ R n / (n:ℝ))) ?_ ?_
  · exact sum_congr rfl fun n _ => by rw [mangoldt_coeff,mul_comm]
  rw [divisor_sum Λ (fun n => ψ R n / (n:ℝ))]
  refine sum_congr rfl fun a _ => ?_
  rw [summatory,mul_sum,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [MixedInput.psi_mul,Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem log_factorial {m n : ℕ} (hm : m ≤ n) :
    log (m.factorial:ℝ) = ∑ d ∈ Icc 1 n, Λ d * ((m/d:ℕ):ℝ) := by
  have hprod : log (m.factorial:ℝ) = ∑ i ∈ cut m, log (i:ℝ) := by
    rw [cut,Nat.floor_natCast,← MixedDiagonal.shift (fun i => log (i:ℝ)),
      ← prod_range_add_one_eq_factorial,Nat.cast_prod,Real.log_prod]
    exact fun i _ => by positivity
  have hs := divisor_sum Λ (fun _ => 1) m
  simp only [mangoldt_coeff,mul_one,sum_const,nsmul_eq_mul,cut,Nat.card_Icc,
    Nat.add_sub_cancel,Nat.floor_div_natCast,Nat.floor_natCast] at hs
  rw [hprod,cut,Nat.floor_natCast,hs]
  apply sum_subset (Icc_subset_Icc le_rfl hm)
  intro i hi hni
  have hi' : m < i := lt_of_not_ge (fun e => hni (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,e⟩))
  rw [Nat.div_eq_of_lt hi',Nat.cast_zero,mul_zero]

/-- The contribution above the larger half is bounded by the log of
a binomial coefficient, hence by the total length. -/
theorem mangoldt_step (a b : ℕ) (ha : a ≤ b) (hb : 0 < b) :
    (∑ d ∈ Icc 1 (a+b), Λ d) - (∑ d ∈ Icc 1 b, Λ d) ≤ ((a+b:ℕ):ℝ) := by
  have hpos : 0 < a+b := by omega
  have hch : 0 < (a+b).choose b := Nat.choose_pos (by omega)
  have hlog : log ((a+b).choose b:ℝ) ≤ ((a+b:ℕ):ℝ) := by
    have hu : ((a+b).choose b:ℝ) ≤ (2:ℝ)^(a+b) := by
      exact_mod_cast (Nat.choose_le_two_pow (a+b) b hpos).le
    refine (log_le_log (by positivity) hu).trans ?_
    rw [log_pow]
    exact mul_le_of_le_one_right (by positivity)
      (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  have he : log (((a+b).factorial:ℕ):ℝ) = log ((a+b).choose b:ℝ) +
      log (a.factorial:ℝ) + log (b.factorial:ℝ) := by
    rw [← Nat.add_choose_mul_factorial_mul_factorial a b,Nat.cast_mul,Nat.cast_mul,
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  have hi : Icc 1 b ⊆ Icc 1 (a+b) := Icc_subset_Icc le_rfl (by omega)
  apply le_trans _ hlog
  rw [show log ((a+b).choose b:ℝ) = log ((a+b).factorial:ℝ) -
      log (a.factorial:ℝ) - log (b.factorial:ℝ) by linarith,
    log_factorial (le_refl (a+b)),log_factorial (Nat.le_add_right a b),
    log_factorial (Nat.le_add_left b a),← sum_sub_distrib,← sum_sub_distrib,
    ← sum_sdiff_eq_sub hi]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (sdiff_subset : Icc 1 (a+b) \ Icc 1 b ⊆ Icc 1 (a+b)) ?_)
  · refine sum_le_sum fun d hd => ?_
    obtain ⟨h,h'⟩ := mem_sdiff.mp hd
    obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp h
    have hd' : b < d := lt_of_not_ge (fun e => h' (mem_Icc.mpr ⟨hd₁,e⟩))
    rw [Nat.div_eq_of_lt hd',Nat.div_eq_of_lt (ha.trans_lt hd'),Nat.cast_zero,
      mul_zero,sub_zero,sub_zero]
    exact le_mul_of_one_le_right ArithmeticFunction.vonMangoldt_nonneg
      (by exact_mod_cast Nat.div_pos hd₂ hd₁)
  · intro d _ _
    rw [sub_nonneg,le_sub_iff_add_le,← mul_add,← Nat.cast_add,Nat.add_comm (b/d)]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.add_div_le_add_div _ _ _))
      ArithmeticFunction.vonMangoldt_nonneg

theorem chebyshev_bound (x : ℝ) (hx : 1 ≤ x) : (∑ d ∈ cut x, Λ d) ≤ 3*x := by
  have h (n : ℕ) : (∑ d ∈ Icc 1 n, Λ d) ≤ 3*(n:ℝ) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n ≤ 1
      · interval_cases n <;> simp
      let a := n/2
      let b := n-a
      have hab : a+b = n := by unfold a b; omega
      have hu := mangoldt_step a b (by unfold b a; omega) (by unfold b a; omega)
      rw [hab] at hu
      have hv := ih b (by unfold b a; omega)
      have hw : 3*(b:ℝ) ≤ 2*(n:ℝ) := by
        exact_mod_cast (show 3*b ≤ 2*n by unfold b a; omega)
      linarith
  exact (h ⌊x⌋₊).trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by norm_num))

theorem mangoldt_cost (R : Pair) {x : ℝ} (hx : 1 ≤ x) :
    |(∑ n ∈ cut x, ψ R n / (n:ℝ) * Λ n) * Lproduct R -
      ∑ n ∈ cut x, ψ R n / (n:ℝ) * log (n:ℝ)| ≤ 3 * period R := by
  have hq : 0 ≤ period R := by unfold period; positivity
  have hxp : 0 < x := by linarith
  rw [log_identity R hx,sum_mul,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ n ∈ cut x, Λ n * (period R / x) := by
      refine sum_le_sum fun n hn => ?_
      have hnp := (bounds hn).1
      have hu := tail_bound R (x/n) ((one_le_div hnp).mpr (bounds hn).2)
      rw [← mul_sub,abs_mul,abs_mul,abs_div,abs_of_pos hnp,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,abs_sub_comm]
      refine (mul_le_mul (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (point_bound R n) hnp.le)
          ArithmeticFunction.vonMangoldt_nonneg) hu (abs_nonneg _)
          (mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg)).trans_eq ?_
      field_simp
      ring
    _ ≤ 3 * period R := by
      rw [← sum_mul]
      refine (mul_le_mul_of_nonneg_right (chebyshev_bound x hx) (by positivity :
        0 ≤ period R / x)).trans_eq ?_
      field_simp
      ring

/-- For each fixed pair, the normalized von Mangoldt sum of the product
character stays bounded over all real upper endpoints at least one. -/
theorem mangoldt_bound (R : Pair) (d : MixedInput.AdditiveDavenport) :
    ∃ B : ℝ, ∀ x : ℝ, 1 ≤ x → |∑ n ∈ cut x, ψ R n / (n:ℝ) * Λ n| ≤ B := by
  obtain ⟨_,_,hL,_⟩ := MixedInput.additive_input R d
  obtain ⟨C,hC⟩ := log_bounded R
  refine ⟨(3*period R + C) / Lproduct R,?_⟩
  intro x hx
  rw [le_div_iff₀ hL.pos,← abs_of_pos hL.pos,← abs_mul]
  have ht := abs_sub_le ((∑ n ∈ cut x, ψ R n / (n:ℝ) * Λ n) * Lproduct R)
    (∑ n ∈ cut x, ψ R n / (n:ℝ) * log (n:ℝ)) 0
  rw [sub_zero,sub_zero] at ht
  exact ht.trans (add_le_add (mangoldt_cost R hx) (hC x hx))

end QuadraticTwists.Arithmetic.MixedCharacter
