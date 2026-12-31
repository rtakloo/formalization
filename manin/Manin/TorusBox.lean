import Manin.VolumeDensity
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! Lemma 8.3. A selected character can be absorbed into the adelic
test. All other modes have zero limit. Express both cases by a single
finite sum before applying orthogonality. -/
namespace Manin
open MeasureTheory Filter Topology
open scoped Classical

variable {Y W Z H E : Type*} [MeasurableSpace Y] [NormedAddCommGroup W] [MeasurableSpace W] [Preorder W]
    [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    [CommGroup H] [TopologicalSpace H] [Fintype E]
    {ν : Measure Y} {u : Y → W} {ξ : Y → Z} {a : Y → H} {dw : Measure W}
    {ω : Measure Z} {ρT : ℝ} {σ : E → (H →ₜ* Circle)} {e : E → Z → ℂ}

omit [CompactSpace Z] [OpensMeasurableSpace Z] in
theorem torus_box_limit
    (hσ : Function.Injective σ) (he : ∀ i, Continuous (e i))
    (ha : ∀ i y, e i (ξ y) = (σ i (a y) : ℂ))
    (h0 : ∀ (f : C(Z,ℂ)) (ψ : W → ℂ), Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun t => ∫ y, f (ξ y) * ψ (u y - t) ∂ν) atTop
        (𝓝 ((ρT : ℂ) * (∫ z, f z ∂ω) * ∫ w, ψ w ∂dw)))
    (χ : H →ₜ* Circle)
    (hz : χ ∉ Set.range σ → ∀ (f : C(Z,ℂ)) (ψ : W → ℂ), Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun t => ∫ y, f (ξ y) * (χ (a y) : ℂ) * ψ (u y - t) ∂ν) atTop (𝓝 0))
    (f : C(Z,ℂ)) {ψ : W → ℂ} (hc : Continuous ψ) (hk : HasCompactSupport ψ) :
    Tendsto (fun t => ∫ y, f (ξ y) * (χ (a y) : ℂ) * ψ (u y - t) ∂ν) atTop
      (𝓝 ((ρT : ℂ) * (∑ i, if χ = σ i then ∫ z, f z * e i z ∂ω else 0) *
        ∫ w, ψ w ∂dw)) := by
  by_cases h : χ ∈ Set.range σ
  · obtain ⟨i,rfl⟩ := h
    rw [Fintype.sum_eq_single i,if_pos rfl]
    · simpa only [ContinuousMap.coe_mk, ha] using
        h0 ⟨fun z => f z * e i z, f.continuous.mul (he i)⟩ ψ hc hk
    · exact fun j hj => if_neg (fun hij => hj (hσ hij.symm))
  · have hn : ∀ i, χ ≠ σ i := fun i hi => h ⟨i,hi.symm⟩
    simpa only [hn, ↓reduceIte,Finset.sum_const_zero,mul_zero,zero_mul] using
      hz h f ψ hc hk

variable [BorelSpace W] [MeasurableSpace H] [OpensMeasurableSpace H]

omit [Preorder W] in
theorem torus_box_bound (hb : VolumeBoxBound ν u) (hu : Measurable u)
    (ha : Measurable a) (hξ : Measurable ξ) (χ : H →ₜ* Circle)
    {ψ : W → ℂ} (hc : Continuous ψ) (hk : HasCompactSupport ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : W) (f : C(Z,ℂ)),
      Integrable (fun y => f (ξ y) * (χ (a y) : ℂ) * ψ (u y - t)) ν ∧
      ‖∫ y, f (ξ y) * (χ (a y) : ℂ) * ψ (u y - t) ∂ν‖ ≤ M * ‖f‖ := by
  have hχ : Continuous (fun x => (χ x : ℂ)) := continuous_subtype_val.comp (map_continuous χ)
  exact volume_test_bound hb hu (hχ.measurable.comp ha) (fun y => (Circle.norm_coe _).le)
    hξ hc hk

end Manin
