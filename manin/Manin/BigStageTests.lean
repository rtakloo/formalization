import Manin.BigComplexTests
import Manin.BigTest
import Manin.StageBase
import Manin.ProbabilityTests
import Mathlib.Probability.ConditionalProbability

/-! Proposition 11.1 supplies the scalar test hypothesis of Proposition 6.1
for the normalized ball law. Empty products supply the total mass test. -/
namespace Manin

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

variable {ι J D : Type*} {Y : ι → Type*} [MeasurableSpace D]
    [∀ v, TopologicalSpace (Y v)] [∀ v, MeasurableSpace (Y v)]
    [∀ v, CompactSpace (Y v)] [∀ v, T2Space (Y v)]
    [∀ v, OpensMeasurableSpace (Y v)] [OpensMeasurableSpace (∀ v, Y v)]
    (m : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (m v)]
    {y : D → (∀ v, Y v)} {ν : J → Measure D} {l : Filter J}

theorem big_scalar_stage_of_products [∀ i, IsFiniteMeasure (ν i)] (hy : Measurable y)
    (ht : ∀ (s : Finset ι) (f : ∀ v, Y v →ᵇ ℝ), (∀ v ∈ s, ∀ x, 0 ≤ f v x) →
      Tendsto (fun i => ∫ d, ∏ v ∈ s, f v (y d v) ∂ν i) l
        (𝓝 (∏ v ∈ s, ∫ x, f v x ∂m v))) :
    ScalarStageTests m y ν l 1 := by
  have hc : Tendsto (fun i => (ν i).real Set.univ) l (𝓝 1) := by
    simpa only [Finset.prod_empty,integral_const,smul_eq_mul,mul_one] using
      ht ∅ (fun _ => 1) (by simp)
  let p : ∀ v, C((∀ w, Y w),Y v) := fun v => ⟨fun z => z v,continuous_apply v⟩
  have hp : ∀ x z, x ≠ z → ∃ v, p v x ≠ p v z := by
    intro x z hx
    by_contra! he
    exact hx (funext he)
  have hprod (G : C((∀ v, Y v),ℂ)) (hG : G ∈ bigNonnegProducts p) :
      Tendsto (fun i => ∫ d, (1 : C(Unit,ℂ)) () * G (y d) ∂ν i) l
        (𝓝 ((1 : ℂ) * ∫ z, G z ∂Measure.infinitePi m)) := by
    obtain ⟨s,f,hn,hg⟩ := hG
    have hgi : (∫ z, G z ∂Measure.infinitePi m) = ((∏ v ∈ s, ∫ x, f v x ∂m v : ℝ) : ℂ) := by
      have hgm := integral_probability_tests m s (fun v x => (f v x : ℂ))
        (fun v _ => Complex.continuous_ofReal.measurable.comp (f v).continuous.measurable)
      simp only [integral_complex_ofReal] at hgm
      simp only [hg,Complex.ofReal_prod]
      exact hgm
    rw [hgi]
    have hh := (ht s (fun v => BoundedContinuousFunction.mkOfCompact (f v)) hn).ofReal
    simpa only [ContinuousMap.one_apply,one_mul,hg,integral_complex_ofReal,
      BoundedContinuousFunction.mkOfCompact_apply] using hh
  intro h _ hh _
  have H := stage_limit_of_mem_closure_span (x := fun _ : D => ()) (σ := Measure.infinitePi m)
    (C := 1) measurable_const hy hc (1 : C(Unit,ℂ)) hprod (h := ⟨h,hh⟩)
    (big_dense_nonneg_products p hp _)
  simpa only [ContinuousMap.one_apply,one_mul,Complex.ofReal_one] using H

theorem big_scalar_stage_of_balls {μ : Measure D} {W : J → Set D} (hy : Measurable y)
    (ht : ∀ (s : Finset ι) (f : ∀ v, Y v →ᵇ ℝ), (∀ v ∈ s, ∀ x, 0 ≤ f v x) →
      Tendsto (fun i => (∫ d in W i, ∏ v ∈ s, f v (y d v) ∂μ) / μ.real (W i)) l
        (𝓝 (∏ v ∈ s, ∫ x, f v x ∂m v))) :
    ScalarStageTests m y (fun i => ProbabilityTheory.cond μ (W i)) l 1 := by
  apply big_scalar_stage_of_products m hy
  intro s f hn
  simp only [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  simpa only [measureReal_def,div_eq_mul_inv,mul_comm] using ht s f hn

theorem big_stage_of_angular {R : Type*} [Fintype R] {μ : Measure D} {H : D → ℝ}
    {a M r : ℝ} {ℓ ρ : R → ℝ} {I : ι → ℝ} {ζ : R → ι → ℝ}
    (hy : Measurable y) (hH : ∀ d, 0 < H d) (hm : Measurable H) (ha : 0 < a)
    (hℓ : ∀ j, 0 < ℓ j) (hρ : ∀ j, 0 < ρ j)
    (hI : ∀ v, 0 < I v) (hζ : ∀ j v, 0 < ζ j v)
    (he : Summable fun v => ‖bigEulerFactor I ζ v - 1‖)
    (hvol : r = 1 / ((Nat.factorial (Fintype.card R - 1) : ℝ) * ∏ j, ℓ j))
    (hM : 0 ≤ M) (hs : BigSlabBound μ (fun d => Real.log (H d)) a (Fintype.card R) M)
    (hw : ∀ (s : Finset ι) (f : ∀ v, Y v →ᵇ ℝ), (∀ v ∈ s, ∀ x, 0 ≤ f v x) →
      ∃ T : ι → ℝ, (∀ v ∉ s, T v = I v) ∧ (∀ v ∈ s, T v = I v * ∫ x, f v x ∂m v) ∧
        BigTestAngular μ H (fun d => ∏ v ∈ s, f v (y d v)) a (Fintype.card R)
          (bigLeading ρ T ζ * r)) :
    ScalarStageTests m y (fun B : ℝ => ProbabilityTheory.cond μ {d | H d ≤ B}) atTop 1 := by
  obtain ⟨T,hT,_,h0⟩ := hw ∅ (fun _ => 1) (by simp)
  have heq : T = I := funext fun v => hT v (by simp)
  have hv : BigAngularTests μ (fun d => Real.log (H d)) a (Fintype.card R)
      (bigLeading ρ I ζ * r) := by
    intro q hq hk
    have hp (d : D) : H d ^ (-a) = Real.exp (-a * Real.log (H d)) := by
      rw [Real.rpow_def_of_pos (hH d),mul_comm]
    simpa only [heq,Finset.prod_empty,one_mul,hp] using h0 q hq hk
  apply big_scalar_stage_of_balls m hy
  intro s f hn
  obtain ⟨T',ht,hts,hf⟩ := hw s f hn
  exact big_product_test_limit hH hm ha hℓ hρ hI hζ he hvol hM hs hv s (fun v d => y d v)
    (fun v _ => (measurable_pi_apply v).comp hy) f hn m ht hts hf

end Manin
