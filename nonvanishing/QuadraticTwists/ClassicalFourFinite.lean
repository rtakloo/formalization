import QuadraticTwists.ClassicalFourDiscrete
import QuadraticTwists.ClassicalFourSum
import QuadraticTwists.DivisorGrowth

/-! # Finite convolution of Lemma 4.1 -/
noncomputable section
namespace QuadraticTwists.ClassicalFour
open Arithmetic Arithmetic.TraceError Real Finset

def bfFinite (φ : ℝ → ℝ) (r : ℕ) :=
  ∑ x ∈ Ico 1 r, tau x * tau (r-x) * (φ ((x:ℝ)/r) / √(r:ℝ))

def cosineSum (K : ℝ) (r : ℕ) :=
  ∑ x ∈ Ico 1 r, tau x * tau (r-x) / ((x:ℝ) * ((r-x:ℕ):ℝ))^(1/4:ℝ) *
    cos ((K-1)*(arctan √((x:ℝ)/((r-x:ℕ):ℝ))-π/4))

theorem finite_error {r : ℕ} (hr : 1 ≤ r) {k A : ℝ} {φ : ℝ → ℝ}
    (h : Legendre k A φ) (hk : 1/2 < k)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D)
    (ht : ∀ n : ℕ, 0 < n → tau n ≤ D * (n:ℝ)^(ε/2)) :
    |bfFinite φ r - A / √2 * cosineSum (2*k) r| ≤
      8 * D^2 * (|A|/(4*(k-1/2))) * (r:ℝ)^(1/2+ε) := by
  have hp := sub_pos.mpr hk
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  let B := D^2 * (r:ℝ)^ε * (|A|/(4*(k-1/2))) * r
  have hB : 0 ≤ B := by unfold B; positivity
  rw [bfFinite,cosineSum,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := B * ∑ x ∈ Ico 1 r, 1 / ((x:ℝ) * ((r-x:ℕ):ℝ))^(3/4:ℝ))
  · rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    obtain ⟨hx, hx'⟩ := mem_Ico.mp hx
    have hy := Nat.sub_pos_of_lt hx'
    have hxp : 0 < (x:ℝ) := by exact_mod_cast hx
    have hyp : 0 < ((r-x:ℕ):ℝ) := by exact_mod_cast hy
    have ht' : tau x * tau (r-x) ≤ D^2 * (r:ℝ)^ε := by
      have hdiv {n : ℕ} (hn : 0 < n) (hnr : n ≤ r) : tau n ≤ D * (r:ℝ)^(ε/2) :=
        (ht n hn).trans (mul_le_mul_of_nonneg_left
          (rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hnr) (by positivity)) hD.le)
      have hh := mul_le_mul (hdiv hx hx'.le) (hdiv hy (Nat.sub_le _ _))
        (show 0 ≤ tau (r-x) by unfold tau; positivity) (by positivity)
      rw [mul_mul_mul_comm,← pow_two,← rpow_add hr',add_halves] at hh
      exact hh
    have he := discrete_error h hk hxp hyp
      (show (x:ℝ) + ((r-x:ℕ):ℝ) = r by rw [← Nat.cast_add,Nat.add_sub_of_le hx'.le])
    let p := (x:ℝ) * ((r-x:ℕ):ℝ)
    let c := cos ((2*k-1)*(arctan √((x:ℝ)/((r-x:ℕ):ℝ))-π/4))
    rw [show A / √2 * (tau x * tau (r-x) / p^(1/4:ℝ) * c) =
        tau x * tau (r-x) * (A / √2 / p^(1/4:ℝ) * c) by ring,
      ← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ tau x * tau (r-x) by unfold tau; positivity)]
    apply (mul_le_mul ht' he (abs_nonneg _) (by positivity)).trans
    unfold B
    exact le_of_eq (by ring)
  · apply (mul_le_mul_of_nonneg_left (convolution_sum hr) hB).trans
    unfold B
    rw [rpow_add hr',← sqrt_eq_rpow]
    apply le_of_eq
    calc
      _ = 8 * D^2 * (|A|/(4*(k-1/2))) * (((r:ℝ)/√(r:ℝ)) * (r:ℝ)^ε) := by ring
      _ = _ := by rw [div_sqrt]

end QuadraticTwists.ClassicalFour
