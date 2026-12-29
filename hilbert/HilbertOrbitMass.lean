import HilbertAbsoluteWW
import HilbertGlobalUnfold

/-! §25. Absolute convergence for the open adelic integral, with
the unscaled local majorant after taking absolute values. -/
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Boxes Real Finset
variable {V α A G : Type} [Fintype V] [DecidableEq V]
  [AddGroup G] [MeasurableSpace G] [Countable G] [AddAction G A]
  [MeasurableSpace A] [MeasurableVAdd G A] {μ : Measure A}
  [VAddInvariantMeasure G A μ] {s : Set A} [Countable α]

theorem open_absolute (v : V) (h : IsAddFundamentalDomain G s μ)
    (u : α → A → ℂ) (hi : ∀ x, Integrable (u x) μ) (t : α → V → ℝ)
    {M C : ℝ} (hm : 0 < M) (hc : 0 ≤ C)
    (hs : ∀ x, (∫ z, ‖u x z‖ ∂μ) ≠ 0 → ∀ j, 0 < t x j)
    (sep : ∀ x, (∫ z, ‖u x z‖ ∂μ) ≠ 0 → ∀ y, (∫ z, ‖u y z‖ ∂μ) ≠ 0 →
      x ≠ y → 1/M ≤ ∏ j, |t x j-t y j|)
    (low : ∀ x, (∫ z, ‖u x z‖ ∂μ) ≠ 0 → 1/M ≤ ∏ j, |t x j|)
    (major : ∀ x, (∫ z, ‖u x z‖ ∂μ) ≠ 0 →
      (∫ z, ‖u x z‖ ∂μ) ≤ C * ∏ j, min 1 (t x j^(-3/2:ℝ))) :
    Summable (fun x => ∫ z, ‖u x z‖ ∂μ) ∧
    (∫ z in s, ∑' p : α × G, u p.1 (p.2 +ᵥ z) ∂μ) = ∑' x, ∫ z, u x z ∂μ := by
  let D := (2:ℝ)^(3/2:ℝ)
  have hd : 1 ≤ D := one_le_rpow (by norm_num) (by norm_num)
  have H := absolute_cells v t (fun x => ∫ z, ‖u x z‖ ∂μ) hm
    (show 0 ≤ C*D^Fintype.card V by unfold D; positivity)
    (by norm_num : (0:ℝ) < 1/4) (by norm_num)
    (fun _ => integral_nonneg fun _ => norm_nonneg _) hs sep low
  suffices ha : Summable (fun x => ∫ z, ‖u x z‖ ∂μ) from ⟨ha,unfold_orbits h u hi ha⟩
  refine (H ?_).1
  intro x hx a box
  refine (major x hx).trans ?_
  rw [mul_assoc,← card_univ,← prod_const,← prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left (prod_le_prod (fun j _ =>
    le_min zero_le_one (rpow_nonneg (hs x hx j).le _)) ?_) hc
  intro j _
  rw [mul_min_of_nonneg _ _ (zero_le_one.trans hd),mul_one]
  refine le_min ((min_le_left _ _).trans hd) ((min_le_right _ _).trans ?_)
  have ht := rpow_le_rpow_of_nonpos (side_pos _) (box j).2 (by norm_num : (-3/2:ℝ) ≤ 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (zero_le_one.trans hd))
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (hs x hx j).le,← mul_assoc]
  unfold D
  rw [← rpow_add (by norm_num : (0:ℝ)<2)]
  norm_num

end QuadraticTwists.Hilbert.Hecke
