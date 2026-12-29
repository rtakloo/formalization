import HilbertMixedArchLoss

/-! §25. Absorb the norm loss into the regular real product. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory NumberField Real Finset Oscillation

theorem mixed_joint_loss (n : ℕ) (hn : 3 ≤ n) (t : ℝ) (ht : t ≠ 0) (ε : ℝ) :
    (max 1 |t|)^ε * mixedJointMass n t ≤
      (mixedRealCost n * (2*π)) * (max 1 |t|)^(ε-2) := by
  have hp : 0 < max 1 |t| := by positivity
  refine (mul_le_mul_of_nonneg_left (mixed_joint_bound n hn ht).2
    (rpow_nonneg hp.le ε)).trans ?_
  rw [mul_left_comm,sub_eq_add_neg ε,Real.rpow_add hp]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mixed_cost_nonneg n) (by positivity))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total |t| 1 with h|h
  · rw [max_eq_left h,one_rpow]; exact min_le_left _ _
  rw [max_eq_right h]
  refine (min_le_right _ _).trans (rpow_le_rpow_of_exponent_le h ?_)
  push_cast
  linarith [show (3:ℝ) ≤ n by exact_mod_cast hn]

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F

def mixedArchMass (n : V → ℕ) (t : Fˣ) :=
  ∏ j, mixedJointMass (n j) (arch IsTotallyReal.isReal (t:F) j)

theorem mixed_arch_absolute_product (n : V → ℕ) (hn : ∀ j, 3 ≤ n j) (t : Fˣ)
    {ε : ℝ} (he : 0 < ε) :
    (1+|(Algebra.norm ℚ (t:F):ℝ)|)^ε * mixedArchMass n t ≤
      (2:ℝ)^ε * (∏ j, mixedRealCost (n j) * (2*π)) *
      ∏ j, (max 1 |arch IsTotallyReal.isReal (t:F) j|)^(ε-2) := by
  have hm (j : V) : 0 ≤ mixedJointMass (n j) (arch IsTotallyReal.isReal (t:F) j) :=
    integral_nonneg fun _ => norm_nonneg _
  refine (mul_le_mul_of_nonneg_right (mixed_arch_loss t he)
    (show 0 ≤ mixedArchMass n t from prod_nonneg fun j _ => hm j)).trans ?_
  rw [mixedArchMass,mul_assoc,mul_assoc,← prod_mul_distrib,← prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply prod_le_prod (fun j _ => mul_nonneg (by positivity) (hm j))
  intro j _
  exact mixed_joint_loss _ (hn j) _ ((map_ne_zero (InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal j))).mpr t.ne_zero) ε

end QuadraticTwists.Hilbert.Hecke
