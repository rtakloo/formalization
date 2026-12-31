import Manin.UnitaryDensity
import Manin.UnitaryCountable
import Manin.UnitaryTransport
import Manin.UnitaryUniqueness
import Mathlib.MeasureTheory.Constructions.Pi

/-! A22. Haar probability on the tail and normalized products on the
free coordinates. -/

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

namespace Manin
open NumberField InfinitePlace IsDedekindDomain MeasureTheory TopologicalSpace
open scoped Classical nonZeroDivisors ENNReal
attribute [local instance] unitaryBorel unitaryIdele_countable unitaryFinite_countable

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

theorem unitaryIdeleBorelSpace : BorelSpace (NarrowIdele K) := ⟨rfl⟩
attribute [local instance] unitaryIdeleBorelSpace

theorem unitary_local_compact (v : HeightOneSpectrum (𝓞 K))
    (h : IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K))) :
    LocallyCompactSpace (v.adicCompletion K)ˣ := by
  haveI : LocallyCompactSpace (v.adicCompletion K) :=
    h.locallyCompactSpace_of_mem_nhds_of_addGroup
      ((Valued.valuationSubring_isOpen _).mem_nhds (x := 0) (zero_mem _))
  exact IsOpenUnits.isOpenEmbedding_unitsVal.locallyCompactSpace

abbrev UnitaryTailGroup (S : Finset (PrimeAway q)) := ↥(unitaryKernel (unitarySelected S))

theorem unitaryTailBorel (S : Finset (PrimeAway q)) : BorelSpace (UnitaryTailGroup S) :=
  Subtype.borelSpace (unitaryKernel (unitarySelected S) : Set (NarrowIdele K))
theorem unitary_real_countable : SecondCountableTopology ℝˣ :=
  Units.isEmbedding_val₀.secondCountableTopology

theorem unitary_complex_countable : SecondCountableTopology ℂˣ :=
  Units.isEmbedding_val₀.secondCountableTopology

theorem unitary_tail_countable (S : Finset (PrimeAway q)) :
    SecondCountableTopology (UnitaryTailGroup S) :=
  (Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ unitaryKernel (unitarySelected S))).secondCountableTopology

attribute [local instance] unitaryTailBorel unitary_real_countable unitary_complex_countable
  unitary_tail_countable

theorem unitary_tail_probability (S : Finset (PrimeAway q)) [CompactSpace (UnitaryTailGroup S)] :
    ∃ τ : Measure (UnitaryTailGroup S), τ.IsMulLeftInvariant ∧ IsProbabilityMeasure τ := by
  let B : PositiveCompacts (UnitaryTailGroup S) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  exact ⟨Measure.haarMeasure B, inferInstance, ⟨Measure.haarMeasure_self (K₀ := B)⟩⟩

noncomputable def unitaryBlockMeasure (ν : UnitaryMeasures K) (S : Finset (PrimeAway q)) :
    Measure (UnitaryBlock S) := Measure.pi fun i : S => ν (narrowPlace i.val)

noncomputable def unitaryInfinityMeasure (K : Type) [Field K] [NumberField K] :
    Measure (UnitaryInfinity K) :=
  (Measure.pi fun _ : {v : InfinitePlace K // IsReal v} => unitaryRealMeasure).prod
    (Measure.pi fun _ : {v : InfinitePlace K // IsComplex v} => unitaryComplexMeasure)

noncomputable def unitaryProductMeasure (ν : UnitaryMeasures K) (S : Finset (PrimeAway q))
    (τ : Measure (UnitaryTailGroup S)) : Measure (UnitaryCoordinates S) :=
  ((unitaryInfinityMeasure K).prod ((unitaryBlockMeasure ν (unitaryExtra 1 q)).prod
    (unitaryBlockMeasure ν S))).prod τ

variable (ν : UnitaryMeasures K) [∀ v, SigmaFinite (ν v)] (S : Finset (PrimeAway q))
    (τ : Measure (UnitaryTailGroup S)) [IsProbabilityMeasure τ]

theorem unitary_block_mass (hn : UnitaryNormalized ν) :
    unitaryBlockMeasure ν S (unitaryBlockBox S) = 1 := by
  rw [unitaryBlockMeasure, unitaryBlockBox, Measure.pi_pi]
  exact Finset.prod_eq_one fun i _ => (hn _).2

theorem unitary_product_mass (hn : UnitaryNormalized ν) {μ : Measure (NarrowIdele K)}
    (hm : UnitaryHaar μ) : unitaryProductMeasure ν S τ (unitaryRect S) = μ (unitaryBox K) := by
  letI : SigmaFinite (unitaryBlockMeasure ν S) := by unfold unitaryBlockMeasure; infer_instance
  letI : SigmaFinite (unitaryBlockMeasure ν (unitaryExtra 1 q)) := by unfold unitaryBlockMeasure; infer_instance
  rw [unitaryProductMeasure, unitaryRect, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    unitary_block_mass ν _ hn, unitary_block_mass ν _ hn, measure_univ, mul_one, mul_one, mul_one,
    unitaryInfinityMeasure, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, hm.2.2,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg (by intros; positivity),
    ENNReal.ofReal_prod_of_nonneg (by intros; positivity)]
  simp only [unitary_real_mass, unitary_complex_mass]

private theorem mul_meas {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [Mul X] [ContinuousMul X] : MeasurableMul₂ X :=
  ⟨continuous_mul.measurable⟩

private theorem prod_left {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [Mul X] [Mul Y] [MeasurableMul X] [MeasurableMul Y]
    (a : Measure X) (b : Measure Y) [SigmaFinite a] [SigmaFinite b]
    (ha : a.IsMulLeftInvariant) (hb : b.IsMulLeftInvariant) :
    (a.prod b).IsMulLeftInvariant := by infer_instance

theorem unitary_product_invariant [τ.IsMulLeftInvariant] (hn : UnitaryNormalized ν) :
    (unitaryProductMeasure ν S τ).IsMulLeftInvariant := by
  letI : ∀ v, (ν v).IsHaarMeasure := fun v => (hn v).1
  letI : ∀ v, (ν v).IsMulLeftInvariant := fun v => (hn v).1.toIsMulLeftInvariant
  haveI hA : (unitaryInfinityMeasure K).IsMulLeftInvariant := by
    unfold unitaryInfinityMeasure
    infer_instance
  haveI hB {r : (Ideal (𝓞 K))⁰} (T : Finset (PrimeAway r)) :
      (unitaryBlockMeasure ν T).IsMulLeftInvariant := by
    unfold unitaryBlockMeasure
    infer_instance
  letI : SigmaFinite (unitaryInfinityMeasure K) := by unfold unitaryInfinityMeasure; infer_instance
  letI : SigmaFinite (unitaryBlockMeasure ν S) := by unfold unitaryBlockMeasure; infer_instance
  letI : SigmaFinite (unitaryBlockMeasure ν (unitaryExtra 1 q)) := by unfold unitaryBlockMeasure; infer_instance
  exact prod_left _ τ (prod_left _ _ hA (prod_left _ _ (hB (unitaryExtra 1 q)) (hB S))) ‹_›

theorem unitary_product_sigma : SigmaFinite (unitaryProductMeasure ν S τ) := by
  unfold unitaryProductMeasure unitaryInfinityMeasure unitaryBlockMeasure
  infer_instance

theorem unitary_cylinder_measure [τ.IsMulLeftInvariant] (hn : UnitaryNormalized ν)
    (hl : ∀ v : HeightOneSpectrum (𝓞 K),
      IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
    {μ : Measure (NarrowIdele K)} (hm : UnitaryHaar μ) :
    Measure.map (unitaryJoin S) (unitaryProductMeasure ν S τ) = μ.restrict (unitaryCylinder S) := by
  letI : μ.IsHaarMeasure := hm.1
  letI : MeasurableMul₂ (UnitaryCoordinates S) := mul_meas
  letI : LocallyCompactSpace ℝˣ := IsOpenUnits.isOpenEmbedding_unitsVal.locallyCompactSpace
  letI : LocallyCompactSpace ℂˣ := IsOpenUnits.isOpenEmbedding_unitsVal.locallyCompactSpace
  letI : ∀ v : HeightOneSpectrum (𝓞 K), LocallyCompactSpace (v.adicCompletion K)ˣ :=
    fun v => unitary_local_compact v (hl v)
  letI : CompactSpace (UnitaryTailGroup S) := unitaryKernel_compact _ hl
  letI := unitary_product_invariant ν S τ hn
  letI := unitary_product_sigma ν S τ
  letI := unitary_restrict_sigmaFinite (unitaryCylinderGroup S) (unitaryCylinder_open S)
    (unitaryCoordinates S) μ
  have hp : μ (unitaryBox K) ≠ 0 := by rw [hm.2.2]; positivity
  have hf : μ (unitaryBox K) ≠ ∞ := by rw [hm.2.2]; exact ENNReal.ofReal_ne_top
  refine unitary_compare_haar (unitaryCylinderGroup S) (unitaryCylinder_open S)
    (unitaryCoordinates S) μ (unitaryProductMeasure ν S τ) (unitaryBox K)
    (unitaryBox_subset S) hp hf ?_
  change unitaryProductMeasure ν S τ (unitaryJoin S ⁻¹' unitaryBox K) = _
  rw [unitaryJoin_box, unitary_product_mass ν S τ hn hm]

end Manin
