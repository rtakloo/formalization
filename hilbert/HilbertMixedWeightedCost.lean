import HilbertMixedPowers

/-! §25. Isolate the constant independent of the weight vector and ideal. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real

def mixedWeightedCost (d : ℕ) (D b e : ℝ) :=
  (2^d+1)*(D*4^d)*b^(2-2*e) * (∑' i, mixedGeo (2-2*e+(e-2)) i)^d

theorem mixed_weighted_cost (d : ℕ) {D b e ε K m : ℝ}
    (hD : 0 ≤ D) (hb : 0 < b) (he : 0 < e) (hu : 2*e ≤ ε)
    (hK : 1 ≤ K) (hm : 1 ≤ m) :
    0 ≤ mixedWeightedCost d D b e ∧
    mixedCellsCost d (D * Real.sqrt K * m^(1/2+e)) (b*m/K) e (2-2*e) ≤
      mixedWeightedCost d D b e * K^(-3/2+ε) * m^(5/2+ε) := by
  let G := (∑' i, mixedGeo (2-2*e+(e-2)) i)^d
  have hg : 0 ≤ G := pow_nonneg (tsum_nonneg (mixed_geo_nonneg _)) _
  have hp : 0 ≤ mixedWeightedCost d D b e :=
    mul_nonneg (by positivity) hg
  refine ⟨hp,?_⟩
  rw [mul_assoc (mixedWeightedCost _ _ _ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mixed_powers_le hK hm he hu) hp)
  have h := mixed_powers (e:=e) (zero_lt_one.trans_le hK) (zero_lt_one.trans_le hm) hb
  apply le_of_eq
  unfold mixedCellsCost mixedWeightedCost
  convert congrArg (fun x : ℝ => (2^d+1)*(D*4^d)*x*G) h using 1 <;> unfold G <;> ring

theorem mixed_shrink {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ 2*e ≤ ε ∧ 1 ≤ 2-2*e ∧ 2-2*e+e < 2 := by
  let e := min (ε/2) (1/4)
  have he : 0 < e := by unfold e; positivity
  have hl : e ≤ ε/2 := min_le_left _ _
  have hh : e ≤ 1/4 := min_le_right _ _
  exact ⟨e,he,by linarith,by linarith,by linarith⟩

end QuadraticTwists.Hilbert.Hecke
