import HilbertMixedBudget

/-! §25. Assign one third of the allowed exponent to each divisor
loss. The squared Hecke norm in the radical uses two thirds. -/
namespace QuadraticTwists.Hilbert.Hecke

theorem mixed_epsilon {D R m L T ε : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R) (hm : 0 < m)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (he : 0 < ε) (h : R ≤ m^2 * L * T) :
    D * R^(ε/3) * (D * m^(1/2+ε/3)) ≤ D^2 * L^(ε/3) * m^(1/2+ε) * (1+T)^ε := by
  have ht : T^(ε/3) ≤ (1+T)^ε :=
    (Real.rpow_le_rpow hT (by linarith : T ≤ 1+T) (by positivity : 0 ≤ ε/3)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hr := Real.rpow_le_rpow hR h (by positivity : 0 ≤ ε/3)
  rw [Real.mul_rpow (by positivity) hT,Real.mul_rpow (sq_nonneg m) hL,
    ← Real.rpow_natCast_mul hm.le] at hr
  have hh := hr.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hD)
    (by positivity : 0 ≤ D * m^(1/2+ε/3))).trans_eq ?_
  have hx : m^(1/2+ε) = m^((2:ℕ)*(ε/3)) * m^(1/2+ε/3) := by
    rw [← Real.rpow_add hm]
    push_cast
    ring_nf
  rw [hx]
  ring

end QuadraticTwists.Hilbert.Hecke
