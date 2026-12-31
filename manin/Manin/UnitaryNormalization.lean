import Manin.UnitaryProductMeasure

/-! A25. The empty cylinder exhibits the actual normalization box as a
compact set with nonempty interior. This constructs the ambient Haar
measure before comparing it with any cylinder measure. -/

namespace Manin

open NumberField InfinitePlace IsDedekindDomain MeasureTheory TopologicalSpace Set
open scoped Classical nonZeroDivisors ENNReal
attribute [local instance] unitaryBorel unitaryIdeleBorelSpace unitaryIdele_countable

variable {K : Type} [Field K] [NumberField K]

private theorem annulus_positive (E : Type) [RCLike E] [ProperSpace E] :
    IsCompact {x : Eˣ | ‖x.val‖ ∈ Icc (1 : ℝ) (Real.exp 1)} ∧
      (interior {x : Eˣ | ‖x.val‖ ∈ Icc (1 : ℝ) (Real.exp 1)}).Nonempty := by
  constructor
  · rw [Units.isEmbedding_val₀.isCompact_iff]
    have he : Units.val '' {x : Eˣ | ‖x.val‖ ∈ Icc (1 : ℝ) (Real.exp 1)} =
        {x : E | ‖x‖ ∈ Icc (1 : ℝ) (Real.exp 1)} := by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact hu
      · intro hx
        have hn : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hx.1)
        exact ⟨Units.mk0 x hn, hx, rfl⟩
    rw [he]
    apply (isCompact_closedBall (0 : E) (Real.exp 1)).of_isClosed_subset
    · exact isClosed_Icc.preimage continuous_norm
    · intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hx.2
  · obtain ⟨r, hr, hR⟩ := exists_between (Real.one_lt_exp_iff.mpr zero_lt_one)
    have hp : 0 < r := zero_lt_one.trans hr
    have he : ‖(r : E)‖ = r := by rw [RCLike.norm_ofReal, abs_of_pos hp]
    let u := Units.mk0 (r : E) (norm_pos_iff.mp (hp.trans_eq he.symm))
    refine ⟨u, mem_interior_iff_mem_nhds.mpr ?_⟩
    have hu : ‖u.val‖ ∈ Ioo (1 : ℝ) (Real.exp 1) := by
      change ‖(r : E)‖ ∈ Ioo (1 : ℝ) (Real.exp 1)
      rw [he]
      exact ⟨hr, hR⟩
    exact Filter.mem_of_superset
      ((isOpen_Ioo.preimage Units.continuous_val.norm).mem_nhds hu)
      (fun _ hx => Ioo_subset_Icc_self hx)

private theorem box_pi {ι : Type} [Fintype ι] {E : ι → Type} [∀ i, TopologicalSpace (E i)]
    {U : ∀ i, Set (E i)} (h : ∀ i, IsCompact (U i) ∧ (interior (U i)).Nonempty) :
    IsCompact (univ.pi U) ∧ (interior (univ.pi U)).Nonempty := by
  refine ⟨isCompact_univ_pi (fun i => (h i).1), ?_⟩
  rw [interior_pi_set finite_univ, univ_pi_nonempty_iff]
  exact fun i => (h i).2

private theorem box_prod {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (h : IsCompact A ∧ (interior A).Nonempty)
    (k : IsCompact B ∧ (interior B).Nonempty) :
    IsCompact (A ×ˢ B) ∧ (interior (A ×ˢ B)).Nonempty := by
  rw [interior_prod_eq]
  exact ⟨h.1.prod k.1, h.2.prod k.2⟩

private theorem empty_block {q : (Ideal (𝓞 K))⁰} (S : Finset (PrimeAway q))
    (h : ∀ _ : S, False) :
    IsCompact (unitaryBlockBox S) ∧ (interior (unitaryBlockBox S)).Nonempty := by
  unfold unitaryBlockBox
  exact box_pi fun i => (h i).elim

private theorem empty_rect
    (hl : ∀ v : HeightOneSpectrum (𝓞 K),
      IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K))) :
    let S : Finset (PrimeAway (1 : (Ideal (𝓞 K))⁰)) := ∅
    IsCompact (unitaryRect S) ∧ (interior (unitaryRect S)).Nonempty := by
  let S : Finset (PrimeAway (1 : (Ideal (𝓞 K))⁰)) := ∅
  haveI : CompactSpace (UnitaryTailGroup S) := unitaryKernel_compact _ hl
  have hr : IsCompact unitaryRealAnnulus ∧ (interior unitaryRealAnnulus).Nonempty := by
    simpa only [unitaryRealAnnulus, Real.norm_eq_abs] using annulus_positive ℝ
  have hc : IsCompact unitaryComplexAnnulus ∧ (interior unitaryComplexAnnulus).Nonempty :=
    annulus_positive ℂ
  have h1 : ∀ i : ↥(unitaryExtra 1 (1 : (Ideal (𝓞 K))⁰)), False :=
    fun i => i.val.property.2 ((unitaryExtra_mem i.val).mp i.property)
  have h2 : ∀ i : S, False := fun i => Finset.not_mem_empty _ i.property
  have ht : IsCompact (univ : Set (UnitaryTailGroup S)) ∧
      (interior (univ : Set (UnitaryTailGroup S))).Nonempty := ⟨isCompact_univ, by simp⟩
  change IsCompact (unitaryRect S) ∧ (interior (unitaryRect S)).Nonempty
  unfold unitaryRect
  exact box_prod (box_prod (box_prod (box_pi fun _ => hr) (box_pi fun _ => hc))
    (box_prod (empty_block _ h1) (empty_block _ h2))) ht

variable (hl : ∀ v : HeightOneSpectrum (𝓞 K),
    IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
include hl

theorem unitaryBox_compact_interior :
    IsCompact (unitaryBox K) ∧ (interior (unitaryBox K)).Nonempty := by
  let S : Finset (PrimeAway (1 : (Ideal (𝓞 K))⁰)) := ∅
  have ho : IsOpen (unitaryCylinderGroup S : Set (NarrowIdele K)) := unitaryCylinder_open S
  have he : Topology.IsOpenEmbedding (unitaryJoin S) :=
    ho.isOpenEmbedding_subtypeVal.comp (unitaryCoordinates S).toHomeomorph.isOpenEmbedding
  have hi : unitaryJoin S '' unitaryRect S = unitaryBox K := by
    rw [← unitaryJoin_box, image_preimage_eq_inter_range, inter_eq_self_of_subset_left]
    intro x hx
    obtain ⟨a, ha⟩ := (unitaryCoordinates S).surjective ⟨x, unitaryBox_subset S hx⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  obtain ⟨hc, hn⟩ := empty_rect hl
  rw [← hi]
  exact ⟨hc.image he.continuous,
    (hn.image (unitaryJoin S)).mono (he.isOpenMap.image_interior_subset _)⟩

theorem unitaryIdele_locallyCompact : LocallyCompactSpace (NarrowIdele K) := by
  obtain ⟨hc, x, hx⟩ := unitaryBox_compact_interior hl
  exact hc.locallyCompactSpace_of_mem_nhds_of_group (mem_interior_iff_mem_nhds.mp hx)

theorem unitaryBox_mass (μ : Measure (NarrowIdele K)) [μ.IsHaarMeasure] :
    0 < μ (unitaryBox K) ∧ μ (unitaryBox K) < ∞ := by
  obtain ⟨hc, hn⟩ := unitaryBox_compact_interior hl
  exact ⟨Measure.measure_pos_of_nonempty_interior μ hn, hc.measure_lt_top⟩

theorem unitaryHaar_exists_unique : ∃! μ : Measure (NarrowIdele K), UnitaryHaar μ := by
  haveI := unitaryIdele_locallyCompact hl
  obtain ⟨hc, hn⟩ := unitaryBox_compact_interior hl
  let B : PositiveCompacts (NarrowIdele K) := ⟨⟨unitaryBox K, hc⟩, hn⟩
  let c := ENNReal.ofReal ((∏ _ : {v : InfinitePlace K // IsReal v}, (2 : ℝ)) *
    (∏ _ : {v : InfinitePlace K // IsComplex v}, 4 * Real.pi))
  have hp : c ≠ 0 := by unfold c; positivity
  let μ := c • Measure.haarMeasure B
  haveI : μ.IsHaarMeasure := Measure.IsHaarMeasure.smul _ hp ENNReal.ofReal_ne_top
  refine ⟨μ, ⟨inferInstance, inferInstance, ?_⟩, ?_⟩
  · change (c • Measure.haarMeasure B) B = c
    rw [Measure.smul_apply, smul_eq_mul, Measure.haarMeasure_self, mul_one]
  · intro ν hν
    haveI := hν.1
    have h : ν B = c := hν.2.2
    exact (Measure.haarMeasure_unique ν B).trans (congrArg (· • Measure.haarMeasure B) h)

theorem unitaryHaar_cylinders :
    ∃ μ : Measure (NarrowIdele K), UnitaryHaar μ ∧
      ∀ (ν : UnitaryMeasures K) [∀ v, SigmaFinite (ν v)] (_ : UnitaryNormalized ν)
        {q : (Ideal (𝓞 K))⁰} (S : Finset (PrimeAway q)) (τ : Measure (UnitaryTailGroup S))
        [IsProbabilityMeasure τ] [τ.IsMulLeftInvariant],
        Measure.map (unitaryJoin S) (unitaryProductMeasure ν S τ) =
          μ.restrict (unitaryCylinder S) := by
  obtain ⟨μ, hm, _⟩ := unitaryHaar_exists_unique hl
  exact ⟨μ, hm, fun ν _ hn _ S τ _ _ => unitary_cylinder_measure ν S τ hn hl hm⟩

end Manin
