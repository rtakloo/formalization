import HilbertMixedDyadic
import HilbertMixedGeometric

/-! §25. Move the regular decay to the outer edge of each dyadic
box, at a cost of at most four per real embedding. -/
namespace QuadraticTwists.Hilbert.Hecke
open Real Finset

theorem mixed_box_decay {V : Type} [Fintype V] (X : V → ℝ) {e : ℝ}
    (he : 0 ≤ e) (hu : e < 1) :
    (∏ j, (max 1 |X j|)^(e-2)) ≤
      (4:ℝ)^Fintype.card V * ∏ j, mixedGeo (e-2) (mixedIndex (X j)) := by
  rw [← card_univ,← prod_const,← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => by positivity)
  intro j _
  let R := (2:ℝ)^mixedIndex (X j)
  have hp : 0 < R := by unfold R; positivity
  have h : R / 2 ≤ max 1 |X j| := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
    exact (mixed_index_box (X j)).2
  refine (rpow_le_rpow_of_nonpos (by positivity) h (by linarith : e-2 ≤ 0)).trans ?_
  rw [Real.div_rpow hp.le (by norm_num),div_eq_mul_inv,← Real.rpow_neg (by norm_num),mul_comm]
  have hc : (2:ℝ)^(-(e-2)) ≤ 4 := by
    refine (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by linarith : -(e-2) ≤ 2)).trans ?_
    rw [Real.rpow_two]
    norm_num
  exact mul_le_mul_of_nonneg_right hc (rpow_nonneg hp.le _)

end QuadraticTwists.Hilbert.Hecke
