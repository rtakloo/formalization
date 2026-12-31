import Manin.TubeCondition

/-! Proposition 9.2, Step 4. For a higher pole the unnormalized integral
vanishes on each noncritical ball. Conditioning preserves these zeros,
so only the fraction of critical balls contributes to the bound. -/

namespace Manin

open MeasureTheory Set

variable {X Z : Type*} [MeasurableSpace X] [Fintype Z]
    {μ : Measure X} {T : Set X} {D : Z → Set X} {M : ℝ} {g : X → ℂ}

theorem relative_critical {p : ℕ} {C : ℝ}
    (hT : T = ⋃ z, D z) (hd : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hm : ∀ z, MeasurableSet (D z)) (hM : 0 < M) (he : ∀ z, μ.real (D z) = M)
    (hi : Integrable g (ProbabilityTheory.cond μ T)) (h1 : ∀ x, ‖g x‖ ≤ 1)
    (E : Finset Z) (hcap : (E.card : ℝ) / Fintype.card Z ≤ C / p)
    (hz : ∀ z ∉ E, (∫ x in D z, g x ∂μ) = 0) :
    ‖∫ x, g x ∂ProbabilityTheory.cond μ T‖ ≤ C / p := by
  let ν := ProbabilityTheory.cond μ T
  have hrestr : ν.restrict T = ν := by
    unfold ν ProbabilityTheory.cond
    rw [Measure.restrict_smul, Measure.restrict_restrict_of_subset (Subset.refl T)]
  have hsum : (∫ x, g x ∂ν) = ∑ z ∈ E, ∫ x in D z, g x ∂ν := by
    calc
      _ = ∫ x in T, g x ∂ν := by rw [hrestr]
      _ = ∑ z, ∫ x in D z, g x ∂ν := by
        simpa only [← hT] using integral_fintype_iUnion hm hd (fun _ => hi.integrableOn)
      _ = _ := by
        symm
        refine Finset.sum_subset (Finset.subset_univ E) fun z _ hze => ?_
        have hs : D z ⊆ T := by rw [hT]; exact subset_iUnion D z
        unfold ν ProbabilityTheory.cond
        rw [Measure.restrict_smul, Measure.restrict_restrict_of_subset hs,
          integral_smul_measure, hz z hze, smul_zero]
  have hb (z : Z) : ‖∫ x in D z, g x ∂ν‖ ≤ 1 / (Fintype.card Z : ℝ) := by
    refine (norm_setIntegral_le_of_norm_le_const (f := g) (measure_lt_top ν (D z))
      (fun x _ => h1 x)).trans_eq ?_
    rw [one_mul]
    exact cond_real_tube_point hT hd hm hM he z
  change ‖∫ x, g x ∂ν‖ ≤ _
  rw [hsum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun z _ => hb z)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  exact hcap

end Manin
