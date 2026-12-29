import HilbertMixedCellsSum

/-! §25. Collect the real weight and ideal norm powers from the
scaled lattice estimate before enlarging the exponents. -/
namespace QuadraticTwists.Hilbert.Hecke
open Real

theorem mixed_powers {K m b e : ℝ} (hK : 0 < K) (hm : 0 < m) (hb : 0 < b) :
    Real.sqrt K * m^(1/2+e) * (b*m/K)^(2-2*e) =
      b^(2-2*e) * K^(-3/2+2*e) * m^(5/2-e) := by
  have h1 : K^(-3/2+2*e) = K^((1:ℝ)/2) / K^(2-2*e) := by
    rw [← Real.rpow_sub hK]
    ring_nf
  have h2 : m^(5/2-e) = m^(1/2+e) * m^(2-2*e) := by
    rw [← Real.rpow_add hm]
    ring_nf
  rw [Real.sqrt_eq_rpow,Real.div_rpow (by positivity) hK.le,Real.mul_rpow hb.le hm.le,h1,h2]
  ring

theorem mixed_powers_le {K m e ε : ℝ} (hK : 1 ≤ K) (hm : 1 ≤ m)
    (he : 0 < e) (h : 2*e ≤ ε) :
    K^(-3/2+2*e) * m^(5/2-e) ≤ K^(-3/2+ε) * m^(5/2+ε) := by
  have hk := zero_lt_one.trans_le hK
  have hp := zero_lt_one.trans_le hm
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hK (by linarith))
    (Real.rpow_le_rpow_of_exponent_le hm (by linarith)) (by positivity) (by positivity)

end QuadraticTwists.Hilbert.Hecke
