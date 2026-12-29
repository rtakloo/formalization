import HilbertMixedEpsilon
import HilbertMixedCost

/-! §25. Uniform regular good product with fixed excluded-place caps. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset
open scoped Classical nonZeroDivisors
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
variable {S : Set (Ideal (𝓞 F))} {K : ℝ}
    (E : Finset (FinitePlace F))
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w))
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (mass : ∀ w ∉ E, ν w (unitShell w) = 1)
    (hc : ∀ w ∉ E, BallConductor (F:=F) w (τ w) 0)

def mixedConstant (F : Type) [Field F] [NumberField F]
    (E : Finset (FinitePlace F)) (d : FinitePlace F → ℕ) (ε : ℝ) :=
  (divisorCost F (ε/3))^2 * (Ideal.absNorm (mixedModulus E d):ℝ)^(ε/3)

include mass hc in
theorem mixed_uniform (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    (inv : ∀ w ∉ E, ∀ a : fieldAt w, a ≠ 0 → MeasurePreserving (fun z => a*z) (ν w) (ν w))
    (r : Places S K → ℕ) (t : Fˣ) (d : P → ℕ)
    (cap : ∀ w ∈ E, w (t:F) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^d w)
    {ε : ℝ} (he : 0 < ε) :
    mixedGoodMass E ν τ r t ≤ mixedConstant F E d ε *
      (Ideal.absNorm (idealIndex r):ℝ)^(1/2+ε) * (1+|(Algebra.norm ℚ (t:F):ℝ)|)^ε := by
  by_cases hz : mixedGoodMass E ν τ r t = 0
  · rw [hz,mixedConstant]
    positivity
  have hm : 0 < (Ideal.absNorm (idealIndex r):ℝ) := by
    rw [norm_index,size]
    exact prod_pos fun j _ => pow_pos (lt_of_lt_of_le (by norm_num) (normP_lower j)) _
  have hb := mixed_budget E d bad r t (fun w hw => mixed_good_support ν τ r t w
    (mixed_mass_nonzero E ν τ mass hc r t hz w hw)) cap
  have hd : 0 ≤ divisorCost F (ε/3) := pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  have hr : 0 ≤ mixedRadical (mixedActive E r t) := prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hp : 0 < ε/3 := by positivity
  refine (mixed_active_bound E ν τ mass hc inv r t).2.trans (le_trans ?_
    (mixed_epsilon hd hr hm (Nat.cast_nonneg _) (abs_nonneg _) he hb))
  exact mul_le_mul (mixed_radical_bound hp _) (mixed_cost_bound E bad r t hp)
    (prod_nonneg fun _ _ => by unfold mixedCost; positivity)
    (mul_nonneg hd (Real.rpow_nonneg hr _))

end QuadraticTwists.Hilbert.Hecke
