import HilbertTTError

/-! §28. Reserve a uniform power saving for both errors after
combining the divisor, coefficient and trace losses into ε. -/
namespace QuadraticTwists.Hilbert.Hecke
open Real Filter Topology

theorem trace_saving {θ ε K : ℝ} (ht : 0 < θ) (hu : θ < 1/3)
    (he : 0 ≤ ε) (hb : ε ≤ (1/3-θ)/2) (hk : 1 ≤ K) :
    let X := K^θ
    let δ := (1/3-θ)/2
    1 ≤ X^2 ∧ X^2 ≤ K^(2/3:ℝ) ∧
    K^(-(3:ℝ)/2+ε)*X^((3:ℝ)+ε) ≤ K^(-δ) ∧
    K^(-(1:ℝ)/3+ε)*X ≤ K^(-δ) := by
  intro X δ
  have hp := zero_lt_one.trans_le hk
  have hX : X^2 = K^(θ*2) := by
    unfold X
    rw [Real.rpow_mul hp.le,Real.rpow_two]
  rw [hX]
  refine ⟨one_le_rpow hk (by positivity),rpow_le_rpow_of_exponent_le hk (by linarith),?_,?_⟩
  · unfold X δ
    rw [← Real.rpow_mul hp.le,← Real.rpow_add hp]
    apply rpow_le_rpow_of_exponent_le hk
    nlinarith [mul_le_mul_of_nonneg_right hu.le he]
  · unfold X δ
    rw [← Real.rpow_add hp]
    apply rpow_le_rpow_of_exponent_le hk
    linarith

theorem trace_vanish {θ ε : ℝ} (ht : 0 < θ) (hu : θ < 1/3)
    (he : 0 ≤ ε) (hb : ε ≤ (1/3-θ)/2) (E : ℝ → ℝ) (C : ℝ)
    (h : ∀ᶠ K in atTop, |E K| ≤ C * (K^(-(3:ℝ)/2+ε)*(K^θ)^((3:ℝ)+ε) +
      K^(-(1:ℝ)/3+ε)*K^θ)) (hc : 0 ≤ C) : Tendsto E atTop (𝓝 0) := by
  have t := tendsto_rpow_neg_atTop (show 0 < (1/3-θ)/2 by linarith)
  have a := (t.add t).const_mul C
  rw [add_zero,mul_zero] at a
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ a
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with K hK hk
  obtain ⟨_,_,h₁,h₂⟩ := trace_saving ht hu he hb hk
  rw [Real.norm_eq_abs]
  exact hK.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hc)

end QuadraticTwists.Hilbert.Hecke
