import QuadraticTwists.Diagonal
import QuadraticTwists.DiagonalMellin
import QuadraticTwists.EulerZero
import QuadraticTwists.OffSeries
import QuadraticTwists.Primitive

/-! # Combining the diagonal and zero frequency in §5
The conductor is unrestricted in the estimate for this part of the trace.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Diagonal
open TraceError Sieve SecondStart Functional Real Finset Filter Topology MeasureTheory

theorem divisor_bounds {J : Instance} {η : ℝ} {u r : ℕ} (hu : u ∈ r.divisors)
    (hr : (r:ℝ) ≤ K J ^ (1-η)) :
    0 < u ∧ 0 < r/u ∧ (u:ℝ) ≤ K J ^ (1-η) ∧ ((r/u:ℕ):ℝ) ≤ K J ^ (1-η) := by
  have hp := Nat.pos_of_mem_divisors hu
  have ht := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hu).2)
    (Nat.mem_divisors.mp hu).1
  exact ⟨hp,Nat.div_pos ht hp,(Nat.cast_le.mpr ht).trans hr,
    (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hr⟩

/-- The total remainder of the diagonal and zero frequency in (5.2),
including the outside factors and all divisor pairs. -/
theorem uniform {η A : ℝ} (hη : 0 < η) (hA : 0 < A)
    (H : MellinBounds.Inputs) (hem : EulerZero.EulerMaclaurin)
    (hz : DiagonalMellin.Inputs) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → ∀ r : ℕ,
      (r:ℝ) ≤ K J ^ (1-η) → |error J r| ≤ C * K J ^ (-A) := by
  obtain ⟨B,K₁,hB,hb⟩ := DiagonalMellin.uniform hη (show 0 < A+1 by positivity) hz
  obtain ⟨D,K₂,hD,hd⟩ := EulerZero.estimates_free hη (show 0 < A+1 by positivity) H hem
  refine ⟨4*(B+D),max K₁ K₂,by positivity,?_⟩
  intro J hk r hr
  have hk' := zero_lt_one.trans (weight_gt J)
  have ht := max_le_iff.mp hk
  have he : (r.divisors.card:ℝ) ≤ K J :=
    ((Nat.cast_le.mpr (Nat.card_divisors_le_self r)).trans hr).trans
      ((Real.rpow_le_rpow_of_exponent_le (weight_gt J).le
        (show 1-η ≤ 1 by linarith)).trans_eq (Real.rpow_one _))
  refine (finite_error J (r := r) (L := B*K J ^ (-(A+1))) (T := D*K J ^ (-(A+1))) ?_ ?_).trans ?_
  · intro u hu
    obtain ⟨hp,_,hle,_⟩ := divisor_bounds hu hr
    exact (hb J ht.1 u hp hle).2
  · intro u hu
    obtain ⟨hp,hv,_,hle⟩ := divisor_bounds hu hr
    exact hd J ht.2 u (r/u) hp hv hle
  · rw [← add_mul]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
      (by norm_num : (0:ℝ) ≤ 4)) (by positivity : 0 ≤ (B+D)*K J ^ (-(A+1)))).trans_eq ?_
    have hpow : K J * K J ^ (-(A+1)) = K J ^ (-A) := by
      conv_lhs => lhs; rw [← Real.rpow_one (K J)]
      rw [← Real.rpow_add hk',show (1:ℝ) + -(A+1) = -A by ring]
    rw [show (4:ℝ) * K J * ((B+D) * K J ^ (-(A+1))) =
      4*(B+D)*(K J * K J ^ (-(A+1))) by ring,hpow]

end QuadraticTwists.Arithmetic.Diagonal
