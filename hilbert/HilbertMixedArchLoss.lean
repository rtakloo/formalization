import HilbertMixedRegularJoint
import HilbertWWSeparation

/-! §25. Distribute the finite norm loss over the real embeddings. -/
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real Oscillation

theorem mixed_arch_loss {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (t : Fˣ) {ε : ℝ} (he : 0 < ε) :
    (1+|(Algebra.norm ℚ (t:F):ℝ)|)^ε ≤
      (2:ℝ)^ε * ∏ j, (max 1 |arch IsTotallyReal.isReal (t:F) j|)^ε := by
  let A := fun j => max 1 |arch IsTotallyReal.isReal (t:F) j|
  have hp (j) : 0 ≤ A j := zero_le_one.trans (le_max_left _ _)
  have h1 : 1 ≤ ∏ j, A j := by
    simpa using prod_le_prod (s := univ) (f := fun _ => (1:ℝ)) (g := A)
      (fun _ _ => zero_le_one) (fun _ _ => le_max_left _ _)
  have h2 : |(Algebra.norm ℚ (t:F):ℝ)| ≤ ∏ j, A j := by
    rw [← Rat.cast_abs,← arch_norm IsTotallyReal.isReal]
    exact prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => le_max_right _ _)
  rw [finset_prod_rpow univ A (fun j _ => hp j),← Real.mul_rpow (by norm_num)
    (prod_nonneg fun j _ => hp j),two_mul]
  exact Real.rpow_le_rpow (by positivity) (add_le_add h1 h2) he.le

end QuadraticTwists.Hilbert.Hecke
