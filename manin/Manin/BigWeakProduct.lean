import Manin.BigComplexTests
import Manin.StageBase
import Manin.ProbabilityTests
import Mathlib.Topology.Compactification.OnePoint
import Mathlib.Topology.Algebra.Support

/-! Proposition 11.1. Compactify each coordinate independently. Every
continuous compactly supported function extends by zero to the resulting
compact product. No approximation on a noncompact product is assumed. -/
namespace Manin

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

variable {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]

theorem big_one_point_embedding :
    IsOpenEmbedding (fun x : ∀ i, Y i => fun i => (x i : OnePoint (Y i))) := by
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact continuous_pi fun i => OnePoint.continuous_coe.comp (continuous_apply i)
  · intro x y h
    exact funext fun i => OnePoint.coe_injective (congrFun h i)
  · exact IsOpenMap.piMap (f := fun i => ((↑) : Y i → OnePoint (Y i)))
      (fun _ => OnePoint.isOpenMap_coe) (eventually_cofinite.mpr (Set.toFinite _))

theorem big_extend_zero {U W : Type*} [TopologicalSpace U] [TopologicalSpace W] [T2Space W]
    {e : U → W} (he : IsOpenEmbedding e) {f : U → ℝ} (hf : Continuous f)
    (hk : HasCompactSupport f) :
    ∃ g : W → ℝ, Continuous g ∧ g ∘ e = f := by
  refine ⟨Function.extend e f 0,?_,Function.extend_comp he.injective _ _⟩
  apply continuous_of_tsupport
  intro w hw
  obtain ⟨u,_,rfl⟩ := hk.tsupport_extend_zero_subset he.continuous hw
  rw [← he.continuousAt_iff,Function.extend_comp he.injective]
  exact hf.continuousAt

variable [∀ i, LocallyCompactSpace (Y i)] [∀ i, T2Space (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, OpensMeasurableSpace (Y i)]
    [OpensMeasurableSpace (∀ i, Y i)]
    {J : Type*} {l : Filter J}
    {ν : J → Measure (∀ i, Y i)} [∀ j, IsFiniteMeasure (ν j)]
    (P : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (P i)]

theorem big_compact_of_products
    (ht : ∀ (s : Finset ι) (f : ∀ i, Y i →ᵇ ℝ), (∀ i ∈ s, ∀ x, 0 ≤ f i x) →
      Tendsto (fun j => ∫ y, ∏ i ∈ s, f i (y i) ∂ν j) l
        (𝓝 (∏ i ∈ s, ∫ z, f i z ∂P i)))
    {f : (∀ i, Y i) → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) :
    Tendsto (fun j => ∫ y, f y ∂ν j) l (𝓝 (∫ y, f y ∂Measure.pi P)) := by
  let W := ∀ i, OnePoint (Y i)
  letI : MeasurableSpace W := borel W
  letI : BorelSpace W := ⟨rfl⟩
  let e : (∀ i, Y i) → W := fun x i => (x i : OnePoint (Y i))
  have he : IsOpenEmbedding e := big_one_point_embedding
  have hm : Measurable e := he.continuous.measurable
  let p : ∀ i, C(W,OnePoint (Y i)) := fun i => ⟨fun y => y i,continuous_apply i⟩
  have hp : ∀ x y, x ≠ y → ∃ i, p i x ≠ p i y := by
    intro x y h
    by_contra! hn
    exact h (funext hn)
  have hmass : Tendsto (fun j => (ν j).real univ) l (𝓝 1) := by
    simpa only [Finset.prod_empty,integral_const,smul_eq_mul,mul_one] using
      ht ∅ (fun _ => 1) (by simp)
  have hprod (G : C(W,ℂ)) (hG : G ∈ bigNonnegProducts p) :
      Tendsto (fun j => ∫ y, (1 : C(Unit,ℂ)) () * G (e y) ∂ν j) l
        (𝓝 ((1 : ℂ) * ∫ z, G z ∂(Measure.pi P).map e)) := by
    obtain ⟨s,g,hn,hg⟩ := hG
    let k : ∀ i, Y i →ᵇ ℝ := fun i =>
      (BoundedContinuousFunction.mkOfCompact (g i)).compContinuous
        ⟨((↑) : Y i → OnePoint (Y i)),OnePoint.continuous_coe⟩
    have hkg (y : ∀ i, Y i) : G (e y) = ((∏ i ∈ s, k i (y i) : ℝ) : ℂ) := hg (e y)
    have hgi : (∫ z, G z ∂(Measure.pi P).map e) =
        ((∏ i ∈ s, ∫ z, k i z ∂P i : ℝ) : ℂ) := by
      rw [integral_map hm.aemeasurable G.continuous.measurable.aestronglyMeasurable,
        ← Measure.infinitePi_eq_pi]
      have h := integral_probability_tests P s (fun i x => (k i x : ℂ))
        (fun i _ => Complex.continuous_ofReal.measurable.comp (k i).continuous.measurable)
      simp only [integral_complex_ofReal] at h
      simp only [hkg,Complex.ofReal_prod]
      exact h
    rw [hgi]
    have hlim := (ht s k (fun i hi x => hn i hi (x : OnePoint (Y i)))).ofReal
    simpa only [ContinuousMap.one_apply,one_mul,hkg,integral_complex_ofReal] using hlim
  obtain ⟨g,hg,heq⟩ := big_extend_zero he hf hk
  let G : C(W,ℂ) := ⟨fun w => (g w : ℂ),Complex.continuous_ofReal.comp hg⟩
  have hgf (y) : G (e y) = (f y : ℂ) := congrArg Complex.ofReal (congrFun heq y)
  have h := stage_limit_of_mem_closure_span (x := fun _ : (∀ i, Y i) => ())
    (σ := (Measure.pi P).map e) (C := 1) measurable_const hm hmass (1 : C(Unit,ℂ))
    hprod (h := G) (big_dense_nonneg_products p hp _)
  rw [integral_map hm.aemeasurable G.continuous.measurable.aestronglyMeasurable] at h
  simp only [ContinuousMap.one_apply,one_mul,hgf,integral_complex_ofReal] at h
  simpa only [Function.comp_def,Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp h

end Manin
