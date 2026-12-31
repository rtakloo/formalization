import Manin.UnitaryProductMeasure
import Manin.UnitaryFactors
import Manin.UnitaryInfiniteFactors
import Mathlib.MeasureTheory.Integral.Pi

/-! A23. Evaluate the integrals on the actual cylinders before taking
any limit over the additional places. -/

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

namespace Manin
open NumberField InfinitePlace IsDedekindDomain MeasureTheory
open scoped Classical nonZeroDivisors
attribute [local instance] unitaryBorel unitaryIdele_countable unitaryFinite_countable

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}
    {χ : NarrowIdele K →* ℂ}

attribute [local instance] unitaryIdeleBorelSpace unitaryTailBorel unitary_real_countable
  unitary_complex_countable unitary_tail_countable

private theorem pi_integral {ι : Type} [Fintype ι] {E : ι → Type}
    [m : ∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i)) [h : ∀ i, SigmaFinite (μ i)]
    (f : ∀ i, E i → ℂ) :
    (∫ x, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫ y, f i y ∂μ i := by
  letI : ∀ i, MeasureSpace (E i) := fun i => ⟨μ i⟩
  letI : ∀ i, SigmaFinite (volume : Measure (E i)) := h
  exact integral_fintype_prod_eq_prod ι f

theorem unitary_real_fubini (δ : Bool) (t : ℝ) (s : ℂ) :
    (∫ x, unitaryRealFactor δ t s x ∂unitaryRealMeasure) = unitaryRealIntegral δ t s := by
  rw [unitary_real_transport, unitaryRealIntegral]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x = 0
  · simp [hx]
  · simp only [unitaryRealFactor, unitaryLift_ne hx, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_one]
    ring

theorem unitary_complex_fubini (m : ℤ) (t : ℝ) (s : ℂ) :
    (∫ x, unitaryComplexFactor m t s x ∂unitaryComplexMeasure) = unitaryComplexIntegral m t s := by
  rw [unitary_complex_transport, unitaryComplexIntegral]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x = 0
  · simp [hx]
  · simp only [unitaryComplexFactor, unitaryLift_ne hx, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    ring

noncomputable def unitaryInfinityFactor (d : UnitaryArchData K) (s : ℂ) (a : UnitaryInfinity K) :=
  (∏ i, unitaryRealFactor (d.parity i) (d.realShift i) s (a.1 i)) *
    ∏ j, unitaryComplexFactor (d.angular j) (d.complexShift j) s (a.2 j)

theorem unitary_infinite_fubini (d : UnitaryArchData K) (s : ℂ) :
    (∫ a, unitaryInfinityFactor d s a ∂unitaryInfinityMeasure K) = unitaryArchIntegral d s := by
  unfold unitaryInfinityFactor unitaryInfinityMeasure unitaryArchIntegral
  rw [integral_prod_mul (fun x : {v : InfinitePlace K // IsReal v} → ℝˣ => ∏ i, unitaryRealFactor (d.parity i) (d.realShift i) s (x i))
    (fun y : {v : InfinitePlace K // IsComplex v} → ℂˣ => ∏ j, unitaryComplexFactor (d.angular j) (d.complexShift j) s (y j))]
  rw [pi_integral _ (fun i => unitaryRealFactor (d.parity i) (d.realShift i) s),
    pi_integral _ (fun i => unitaryComplexFactor (d.angular i) (d.complexShift i) s)]
  simp only [unitary_real_fubini, unitary_complex_fubini]

noncomputable def unitaryBlockFactor (q : (Ideal (𝓞 K))⁰) (χ : NarrowIdele K →* ℂ) (s : ℂ)
    {r : (Ideal (𝓞 K))⁰} (S : Finset (PrimeAway r)) (b : UnitaryBlock S) :=
  ∏ i : S, unitaryLocalIntegrand q χ (narrowPlace i.val) s (b i)

theorem unitary_block_fubini (ν : UnitaryMeasures K) [∀ v, SigmaFinite (ν v)]
    (q : (Ideal (𝓞 K))⁰) (χ : NarrowIdele K →* ℂ) (s : ℂ)
    {r : (Ideal (𝓞 K))⁰} (S : Finset (PrimeAway r)) :
    (∫ b, unitaryBlockFactor q χ s S b ∂unitaryBlockMeasure ν S) =
      ∏ P ∈ S, unitaryLocalIntegral ν q χ s (narrowPlace P) := by
  unfold unitaryBlockFactor unitaryBlockMeasure
  rw [pi_integral _ (fun i : S => unitaryLocalIntegrand q χ (narrowPlace i.val) s)]
  exact Finset.prod_attach S (fun P => unitaryLocalIntegral ν q χ s (narrowPlace P))

private theorem pi_L1 {ι : Type} [Fintype ι] {E : ι → Type}
    [m : ∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i)) [h : ∀ i, SigmaFinite (μ i)]
    (f : ∀ i, E i → ℂ) (hf : ∀ i, Integrable (f i) (μ i)) :
    Integrable (fun x => ∏ i, f i (x i)) (Measure.pi μ) := by
  letI : ∀ i, MeasureSpace (E i) := fun i => ⟨μ i⟩
  letI : ∀ i, SigmaFinite (volume : Measure (E i)) := h
  exact Integrable.fintype_prod_dep (f := f) hf

theorem unitary_infinite_L1 (d : UnitaryArchData K) {s : ℂ} (hs : 1 < s.re) :
    Integrable (unitaryInfinityFactor d s) (unitaryInfinityMeasure K) := by
  apply Integrable.of_integral_ne_zero
  rw [unitary_infinite_fubini, unitary_arch_integral d hs]
  exact unitaryGamma_ne d (zero_lt_one.trans hs)

theorem unitary_block_L1 {ν : UnitaryMeasures K} [∀ v, SigmaFinite (ν v)]
    {d : UnitaryArchData K} {s : ℂ} (h : UnitaryLocalL1 ν q χ d s)
    {r : (Ideal (𝓞 K))⁰} (T : Finset (PrimeAway r)) :
    Integrable (unitaryBlockFactor q χ s T) (unitaryBlockMeasure ν T) :=
  pi_L1 (fun i : T => ν (narrowPlace i.val))
    (fun i => unitaryLocalIntegrand q χ (narrowPlace i.val) s) (fun _ => h.1 _)

theorem unitary_cylinder_transport
    (hl : ∀ v : HeightOneSpectrum (𝓞 K),
      IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K))) :
    UnitaryCylinderTransport K := by
  intro q χ d h ht μ hμ hr hb ν hn s hs hi hlocal S
  have hm : UnitaryHaar μ := ⟨hμ, hr, by
    simpa only [UnitaryBoxMass, unitary_real_box, unitary_complex_box] using hb⟩
  letI : ∀ v, (ν v).IsHaarMeasure := fun v => (hn v).1
  letI : ∀ v : HeightOneSpectrum (𝓞 K), LocallyCompactSpace (v.adicCompletion K)ˣ :=
    fun v => unitary_local_compact v (hl v)
  letI : ∀ v, SigmaFinite (ν v) := fun v => by infer_instance
  letI : CompactSpace (UnitaryTailGroup S) := unitaryKernel_compact _ hl
  obtain ⟨τ, hτ, hp⟩ := unitary_tail_probability S
  letI := hτ
  letI := hp
  letI := unitary_product_sigma ν S τ
  have he : MeasurableEmbedding (unitaryJoin S) :=
    ((show IsOpen (unitaryCylinderGroup S : Set (NarrowIdele K)) from unitaryCylinder_open S).isOpenEmbedding_subtypeVal.comp
      (unitaryCoordinates S).toHomeomorph.isOpenEmbedding).measurableEmbedding
  let f := unitaryInfinityFactor d s
  let g := unitaryBlockFactor q χ s (unitaryExtra 1 q)
  let k := unitaryBlockFactor q χ s S
  have hv (a : UnitaryCoordinates S) :
      unitaryIntegrand q χ d s (unitaryJoin S a) = (f a.1.1 * (g a.1.2.1 * k a.1.2.2)) * 1 := by
    rw [unitaryIntegrand, unitaryTest, mul_assoc (unitaryGaussian _ _),
      mul_assoc (unitaryGaussian _ _), unitaryJoin_factors ht, unitaryJoin_arch,
      ← mul_assoc, unitaryInfinity_factors h.2.1, mul_one]
    rfl
  rw [← unitary_cylinder_measure ν S τ hn hl hm, he.integral_map]
  simp_rw [hv]
  unfold unitaryProductMeasure
  letI : SigmaFinite (unitaryInfinityMeasure K) := by unfold unitaryInfinityMeasure; infer_instance
  letI : SigmaFinite (unitaryBlockMeasure ν (unitaryExtra 1 q)) := by unfold unitaryBlockMeasure; infer_instance
  letI : SigmaFinite (unitaryBlockMeasure ν S) := by unfold unitaryBlockMeasure; infer_instance
  have hfg : Integrable (fun x : UnitaryFront S => f x.1 * (g x.2.1 * k x.2.2))
      ((unitaryInfinityMeasure K).prod ((unitaryBlockMeasure ν (unitaryExtra 1 q)).prod
        (unitaryBlockMeasure ν S))) :=
    (unitary_infinite_L1 d hs).mul_prod ((unitary_block_L1 hlocal (unitaryExtra 1 q)).mul_prod
      (unitary_block_L1 hlocal S))
  rw [integral_prod _ (hfg.mul_prod (integrable_const (1 : ℂ)))]
  simp only [integral_const, measureReal_univ_eq_one, one_smul, mul_one]
  rw [integral_prod_mul f (fun y : UnitaryBlock (unitaryExtra 1 q) × UnitaryBlock S => g y.1 * k y.2),
    integral_prod_mul g k]
  simp only [f, g, k, unitary_infinite_fubini, unitary_block_fubini, integral_const,
    measureReal_univ_eq_one, one_smul, mul_one, mul_assoc]

/-- Passing from cylinders to the full integral needs only ordinary
zeta convergence and the local compactness supplied by the coordinator. -/
theorem unitary_factorization_of_full_zeta
    (hl : ∀ v : HeightOneSpectrum (𝓞 K),
      IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
    (hz : UnitaryFullZeta K) : UnitaryFactorization K :=
  unitary_transport_factorization hl hz (unitary_cylinder_transport hl)

end Manin
