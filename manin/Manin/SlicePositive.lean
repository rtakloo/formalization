import Manin.SliceMeasure

/-! Positivity of the mass in (2) from strict inequalities on a finite
generating family and the chart expression of the quotient measure. -/

namespace Manin

open MeasureTheory Filter Set Topology

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- It suffices to test nonnegativity on finitely many generators. -/
theorem mem_dualRegion_of_generators {C : Set E} {S : Finset E}
    (hgen : C ⊆ closure {y | ∃ c : E → ℝ, (∀ g ∈ S, 0 ≤ c g) ∧ y = ∑ g ∈ S, c g • g})
    {p : E →L[ℝ] ℝ} (hp : ∀ g ∈ S, 0 ≤ p g) : p ∈ dualRegion C := by
  intro y hy
  refine closure_minimal ?_ (isClosed_le continuous_const p.continuous) (hgen hy)
  rintro z ⟨c, hc, rfl⟩
  change 0 ≤ p (∑ g ∈ S, c g • g)
  rw [map_sum]
  refine Finset.sum_nonneg fun g hg => ?_
  rw [map_smul, smul_eq_mul]
  exact mul_nonneg (hc g hg) (hp g hg)

/-- A strictly positive dual vector can be scaled onto the slice.
Its finitely many strict inequalities persist on a neighborhood. -/
theorem sliceDirections_interior_nonempty (e : (E →L[ℝ] ℝ) ≃L[ℝ] (W × ℝ))
    {C : Set E} {S : Finset E} {a : E} (he : ∀ t, (e t).2 = t a)
    (ha : a ∈ interior C)
    (hgen : C ⊆ closure {y | ∃ c : E → ℝ, (∀ g ∈ S, 0 ≤ c g) ∧ y = ∑ g ∈ S, c g • g})
    (hpos : ∃ p : E →L[ℝ] ℝ, p ≠ 0 ∧ ∀ g ∈ S, 0 < p g) :
    (interior (sliceDirections e C)).Nonempty := by
  obtain ⟨p, hp0, hp⟩ := hpos
  have hdual := mem_dualRegion_of_generators hgen (p := p) (fun g hg => (hp g hg).le)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp ha)
  have hpa : 0 < p a := by
    have h := norm_le_of_nonneg_on_ball hr (t := p) fun y hy => hdual y (hball hy)
    exact (mul_pos (norm_pos_iff.mpr hp0) hr).trans_le ((le_div_iff₀ hr).mp h)
  let t := (p a)⁻¹ • p
  let v := (e t).1
  have htv : e.symm (v,1) = t := by
    apply e.injective
    rw [e.apply_symm_apply]
    refine Prod.ext rfl ?_
    rw [he]
    change 1 = (p a)⁻¹ * p a
    exact (inv_mul_cancel₀ hpa.ne').symm
  have hnear : ∀ᶠ w in 𝓝 v, ∀ g ∈ S, 0 < e.symm (w,1) g := by
    rw [eventually_all_finset]
    intro g hg
    have hcont : Continuous (fun w : W => e.symm (w,1) g) :=
      (ContinuousLinearMap.apply ℝ ℝ g).continuous.comp
        (e.symm.continuous.comp (continuous_id.prodMk continuous_const))
    have htg : 0 < e.symm (v,1) g := by
      rw [htv]
      exact mul_pos (inv_pos.mpr hpa) (hp g hg)
    exact (hcont.tendsto v).eventually (lt_mem_nhds htg)
  refine ⟨v, mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [hnear] with w hw
  exact mem_dualRegion_of_generators hgen (p := e.symm (w,1)) fun g hg => (hw g hg).le

variable {P A : Type*} [MeasurableSpace A] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)]

/-- Positivity of the slice factor given the quotient measure identity.
Only positivity on nonempty open sets is used from Haar measure. -/
theorem alpha_pos_of_generators (e : (E →L[ℝ] ℝ) ≃L[ℝ] (W × ℝ))
    {C : Set E} {S : Finset E} {a : E} {D : CountingData P A (E →L[ℝ] ℝ)}
    {ν : Measure W} [ν.IsAddHaarMeasure] (he : ∀ t, (e t).2 = t a)
    (ha : a ∈ interior C)
    (hgen : C ⊆ closure {y | ∃ c : E → ℝ, (∀ g ∈ S, 0 ≤ c g) ∧ y = ∑ g ∈ S, c g • g})
    (hpos : ∃ p : E →L[ℝ] ℝ, p ≠ 0 ∧ ∀ g ∈ S, 0 < p g)
    (hσ : D.sigma = (ν.restrict (sliceDirections e C)).map (fun v => e.symm (v,1))) :
    0 < D.alpha := by
  letI := D.sigma_finite
  have hm : Continuous (fun v : W => e.symm (v, (1 : ℝ))) :=
    e.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hposσ : 0 < D.sigma univ := by
    rw [hσ, Measure.map_apply hm.measurable MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter]
    have hi := sliceDirections_interior_nonempty e he ha hgen hpos
    exact (isOpen_interior.measure_pos ν hi).trans_le (measure_mono interior_subset)
  exact ENNReal.toReal_pos hposσ.ne' (measure_ne_top _ _)

end Manin
