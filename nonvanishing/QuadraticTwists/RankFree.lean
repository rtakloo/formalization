import QuadraticTwists.RankScaledBound
import QuadraticTwists.RankConstruction
import QuadraticTwists.LeadingSums

/-! # §21.1 with no separation premise

The differentiated leading sum is estimated directly, as in §§6-9: the
lattice counting of §8 applies to the contracted finite sum, and the
packet representation of the aggregate is not needed.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankReduction
open Real Finset Sieve TraceError Aggregate Hyperbola
open Arithmetic.RankHyperbola (pairError diagonal residual model)
open Arithmetic.Joint.LogTilt.RankProfile

variable {η ε : ℝ} {j l : ℕ}

/-- The differentiated leading sum, as `SquareMain` for §6. -/
def RankMain (j l : ℕ) (η ε : ℝ) : Prop :=
  ∃ C K₀ : ℝ, 0 ≤ C ∧ ∀ J : Instance, K₀ ≤ K J → ∀ R : ℝ, RankRange J j l η R →
    ∀ β : ℕ → ℝ, (∀ r, |β r| ≤ 1) →
      |pairSum R β (RankHyperbola.entry J (model J j l))| ≤
        C * K J ^ (-(1/3:ℝ)+ε) * (J.D.q:ℝ)^(2/3:ℝ) * √R

/-- **The differentiated leading sum is bounded.** -/
theorem rank_main (hs : DiffTrace.GaussianShift) (j l : ℕ) (hη : 0 < η) (he : 0 < ε)
    (H : MellinBounds.Inputs) : RankMain j l η ε := by
  obtain ⟨C,hc,cf⟩ := Lattice.firstDerivative
  set A : ℝ := 4096 * 4^⌈(4:ℝ)^(ε/2)⁻¹⌉₊ with hA
  have ha : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨W,K₀,hW,hw⟩ := Scaled.Rank.main_bound hs j l hc ha he Lattice.differencing cf
    Cost.divisorBound
  refine ⟨W,K₀,hW,?_⟩
  intro J hK R hr β hb
  have hq := conductor_ge J.D
  have hz := hr.2.2.2.1.trans ((Real.rpow_le_rpow_of_exponent_le (weight_gt J).le
    (by linarith : (1:ℝ)-η ≤ 1)).trans_eq (Real.rpow_one _))
  have hl := Scaled.period_le hq hr.2.2.1 hz
  have hf := Scaled.square_factors (Scaled.primary J.D) (show (0:ℝ) < ε/2 by positivity)
  exact hw J hK (Poisson.individual (Gauss.data J.D)) (Poisson.individual (Gauss.data J.D))
    R hr.2.2.1 hr.2.2.2.2 hz (A * (J.D.q:ℝ)^(ε/2)) (by positivity)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hl (by positivity)) ha)
    hf β hb

/-- **§21.1 for one pair of orders.** -/
theorem equation_rank_free (hη : 0 < η) (he : 0 < ε) (H : SplitInputs)
    (Hm : MellinBounds.Inputs) (h : Cost.DivisorBound) (hjl : Even (j+l))
    (hsx : ExpansionAt j l η) : RankConclusion j l η ε := by
  obtain ⟨A,K₁,hA,ha⟩ := diagonal_bound hη H hjl
  obtain ⟨B,K₂,hB,hb⟩ := remainder_estimate_of_expansion hη he h hsx
  obtain ⟨C,K₃,hC,hc⟩ := rank_main (η := η) H.shift j l hη he Hm
  obtain ⟨K₄,hsplit⟩ := split_uniform H j l
  have hz := Z_nonneg
  refine ⟨A+B*Z+C,max (max 6 K₁) (max (max K₂ K₃) K₄),by positivity,?_⟩
  intro J hj R hr
  obtain ⟨⟨hk,h₁⟩,⟨h₂,h₃⟩,h₄⟩ := (show (6 ≤ K J ∧ K₁ ≤ K J) ∧ (K₂ ≤ K J ∧ K₃ ≤ K J)
    ∧ K₄ ≤ K J by simpa only [max_le_iff,and_assoc] using hj)
  have hq := conductor_ge J.D
  have hd (r : ℕ) (hri : r ∈ indices R) : |diagonal J j l r| ≤ A*K J^ε/K J := by
    have hr' : (J.D.q:ℝ)^2*(r:ℝ) ≤ K J ^ (1-η) :=
      (mul_le_mul_of_nonneg_left (le_index hri (zero_le_one.trans hr.2.2.1))
        (by positivity)).trans hr.2.2.2.1
    exact (ha J h₁ r (mem_Icc.mp hri).1 hr').trans
      (div_le_div_of_nonneg_right (le_mul_of_one_le_right hA.le
        (Real.one_le_rpow (weight_gt J).le he.le)) (by linarith))
  apply (DualFinal.sum_bound (weight_gt J).le hq hr.2.2.1 hr.2.2.2.2 hA.le hB.le
    (hsplit J h₄ hr.1 hr.2.1 R (zero_le_one.trans hr.2.2.1)) hd
    (fun u hu v hv => hb J h₂ u v (mem_Icc.mp hu).1 (mem_Icc.mp hv).1
      (rank_saddle_range hr hu hv)) (hc J h₃ R hr)).trans_eq
  ring

/-- **§21.1 for one pair of orders, from the premises alone.** -/
theorem equation_rank_of_inputs_free (hη : 0 < η) (he : 0 < ε) (H : SplitInputs)
    (Hi : StationaryPhase.Rank.Inputs) (Hm : MellinBounds.Inputs)
    (h : Cost.DivisorBound) (hjl : Even (j+l)) : RankConclusion j l η ε :=
  equation_rank_free hη he H Hm h hjl (expansion_at hη Hi j l)

end QuadraticTwists.Arithmetic.RankReduction
