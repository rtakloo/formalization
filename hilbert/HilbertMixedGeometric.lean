import HilbertAbsoluteWW

/-! §25. Sum arbitrary finite families of centered dyadic boxes. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real Finset

def mixedGeo (a : ℝ) (i : ℕ) := ((2:ℝ)^i)^a

theorem mixed_geo_nonneg (a : ℝ) (i : ℕ) : 0 ≤ mixedGeo a i := by
  unfold mixedGeo
  positivity

theorem mixed_geo_sum {a : ℝ} (ha : a < 0) : Summable (mixedGeo a) := by
  have h : (2:ℝ)^a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ha
  have hs := summable_geometric_of_lt_one (by positivity : 0 ≤ (2:ℝ)^a) h
  refine hs.congr fun i => ?_
  rw [mixedGeo,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm]

theorem mixed_geo_boxes {V : Type} [Fintype V] [DecidableEq V]
    {a : ℝ} (ha : a < 0) (s : Finset (V → ℕ)) :
    ∑ i ∈ s, ∏ v, mixedGeo a (i v) ≤ (∑' r, mixedGeo a r)^Fintype.card V := by
  classical
  let t := fun v => s.image (fun i => i v)
  have hs : s ⊆ Fintype.piFinset t :=
    fun i hi => Fintype.mem_piFinset.mpr fun _ => mem_image_of_mem _ hi
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ =>
    prod_nonneg fun _ _ => mixed_geo_nonneg _ _)).trans ?_
  rw [← prod_univ_sum t (fun _ r => mixedGeo a r),← card_univ,← prod_const]
  exact prod_le_prod (fun _ _ => sum_nonneg fun _ _ => mixed_geo_nonneg _ _)
    (fun v _ => (mixed_geo_sum ha).sum_le_tsum (t v) (fun _ _ => mixed_geo_nonneg _ _))

end QuadraticTwists.Hilbert.Hecke
