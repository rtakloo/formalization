import HilbertMixedArchLoss
import HilbertMixedScaledLattice

/-! §25. Put the finite parameter loss on the scaled coordinates. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real NumberField Finset Oscillation
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F

theorem mixed_weight_loss (s : V → ℝ) (hs : ∀ j, 1 ≤ s j) (t : Fˣ)
    {e : ℝ} (he : 0 < e) :
    (1+|(Algebra.norm ℚ (t:F):ℝ)|)^e *
      (∏ j, (1 + |mixedCoords s t j|)^(-(2:ℝ))) ≤
    (2:ℝ)^e * ∏ j, (max 1 |mixedCoords s t j|)^(e-2) := by
  refine (mul_le_mul_of_nonneg_right (mixed_arch_loss t he)
    (prod_nonneg fun _ _ => by positivity)).trans ?_
  rw [mul_assoc,← prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply prod_le_prod (fun _ _ => by positivity)
  intro j _
  have h : |arch IsTotallyReal.isReal (t:F) j| ≤ |mixedCoords s t j| := by
    rw [mixedCoords,abs_mul,abs_of_nonneg (zero_le_one.trans (hs j))]
    exact le_mul_of_one_le_left (abs_nonneg _) (hs j)
  rw [sub_eq_add_neg e,Real.rpow_add (by positivity)]
  exact mul_le_mul (Real.rpow_le_rpow (by positivity) (max_le_max le_rfl h) he.le)
    (Real.rpow_le_rpow_of_nonpos (by positivity)
      (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left zero_le_one)) (by norm_num))
    (by positivity) (by positivity)

end QuadraticTwists.Hilbert.Hecke
