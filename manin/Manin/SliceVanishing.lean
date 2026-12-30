import Manin.SliceMomentBound
import Manin.SliceDecay
import Manin.SliceSqueeze

/-! Proposition 6.1. A single sequence of integrals has representations
by slice averages at each finite set. After taking the second moment
limit at fixed places, the divergence hypothesis forces vanishing. -/

namespace Manin

open MeasureTheory Filter Topology
open scoped Classical

variable {ι E : Type*} [SeminormedAddCommGroup E] {Y : ι → Type*}
    [∀ v, MeasurableSpace (Y v)] (m : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (m v)]
    {Ω : ∀ v, Set (Y v)} {ρ : ℝ} {B bad : Finset ι}
    {f : (∀ v : B, Y v) → ℝ}
    {A : ∀ v, Y v → E → E} {P : Finset ι → E → Prop} {Φ : E}
    {J D : Type*} [MeasurableSpace D] {ν : J → Measure D} [∀ i, IsFiniteMeasure (ν i)]
    {l : Filter J} {c : ℝ} {z : J → ℂ}

theorem slice_vanishing
    (hc : Tendsto (fun i => (ν i).real Set.univ) l (𝓝 c)) (hc₀ : 0 ≤ c)
    (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    (hi : Integrable (fun y => f (B.restrict y)) (Measure.infinitePi m))
    (hΩ : ∀ v, MeasurableSet (Ω v)) (hdiv : ¬ Summable (fun v => (m v).real (Ω v)))
    (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hΦ : P ∅ Φ)
    (hstep : ∀ v ∉ bad, ∀ S : Finset ι, v ∉ S → ∀ x, P S x → ∀ a : Y v,
      P (insert v S) (A v a x) ∧
      (a ∈ Ω v → ‖A v a x‖ ≤ ρ * ‖x‖) ∧ (a ∉ Ω v → ‖A v a x‖ ≤ ‖x‖))
    (ht : ∀ L : List ι, L.Nodup → Disjoint L.toFinset (B ∪ bad) →
      ∃ F : D → ℂ, (∀ i, Integrable F (ν i)) ∧
        (∀ i, Integrable (fun x => ‖F x‖ ^ 2) (ν i)) ∧ (∀ i, z i = ∫ x, F x ∂ν i) ∧
        Tendsto (fun i => ∫ x, ‖F x‖ ^ 2 ∂ν i) l
          (𝓝 (c * ∫ y, ‖sliceProduct A L y Φ‖ ^ 2 * f (B.restrict y) ∂Measure.infinitePi m))) :
    Tendsto z l (𝓝 0) := by
  let R := ∫ y, f (B.restrict y) ∂Measure.infinitePi m
  have hR : 0 ≤ R := integral_nonneg (fun _ => hf₀ _)
  refine slice_squeeze hc (mul_nonneg hc₀ (mul_nonneg (sq_nonneg ‖Φ‖) hR))
    (fun _ hε => exists_slice_product_lt (fun _ => measureReal_nonneg)
      (fun _ => measureReal_le_one) hdiv hρ hρ₁ (B ∪ bad) hε) ?_
  intro S hS
  obtain ⟨F,hF,hF₂,hz,hlim⟩ := ht S.toList S.nodup_toList (by simpa using hS)
  refine ⟨F,_,hF,hF₂,hz,hlim,?_⟩
  have hs (v) (hv : v ∈ S.toList) :=
    hstep v (fun h => Finset.disjoint_left.mp hS (Finset.mem_toList.mp hv)
      (Finset.mem_union_right _ h))
  have hbound (y) := (sliceProduct_bounds hρ hΦ S.nodup_toList hs y).2.2
  simp only [Finset.toList_toFinset] at hbound
  have hBS : Disjoint B S := hS.symm.mono_left Finset.subset_union_left
  have h := slice_moment_bound m hBS hf hf₀ hi (fun v _ => hΩ v) hρ hρ₁
    (fun y => sq_nonneg ‖sliceProduct A S.toList y Φ‖) hbound
  rw [mul_assoc c, mul_assoc (‖Φ‖ ^ 2)]
  exact mul_le_mul_of_nonneg_left h hc₀

end Manin
