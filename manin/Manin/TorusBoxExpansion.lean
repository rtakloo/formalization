import Manin.TorusBox
import Manin.TorusExpansion

/-! Proposition 8.4. Apply the selected and vanishing box limits of
Lemma 8.3 mode by mode, with an adelic test on the compactification. -/

namespace Manin

open MeasureTheory Filter Set Topology
open scoped ComplexConjugate

variable {H E W V L Y Z : Type*} [CommGroup H] [TopologicalSpace H] [T2Space H] [CompactSpace H]
    [MeasurableSpace H] [MeasurableMul H] [Fintype E]
    (dc : Measure H) [IsFiniteMeasure dc] [dc.IsMulLeftInvariant]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W] [Preorder W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [MeasurableSpace L] [BorelSpace L]
    [LocallyCompactSpace L] [OpensMeasurableSpace (H × L)] [MeasurableSpace Y]
    [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (dℓ : Measure L) [SFinite dℓ] [IsFiniteMeasureOnCompacts dℓ]
    {iT sT : ℕ} {ρT : ℝ} {du : Measure W} {dt : Measure V} [SFinite dt]
    {ν : Measure Y} {u : Y → W} {a : Y → H} {ξ : Y → Z} {ω : Measure Z}
    {σ : E → (H →ₜ* Circle)} {e : E → Z → ℂ} {φ : Z → ℂ} {ψ : V → ℂ}
    (D : W ≃L[ℝ] V × L) {l : Filter V}

theorem torus_box_expansion
    (hsep : ∀ x y : H, x ≠ y → ∃ χ : H →ₜ* Circle, χ x ≠ χ y)
    (hs : 0 < sT) (hm : dc.real univ = ρT * (iT : ℝ) / sT)
    (hj : du.map D = ENNReal.ofReal (iT : ℝ) • dt.prod dℓ)
    (hl : Tendsto (fun t => D.symm (t,0)) l atTop)
    (hb : VolumeBoxBound ν u) (hu : Measurable u) (hA : Measurable a) (hξ : Measurable ξ)
    (hσ : Function.Injective σ) (he : ∀ i, Continuous (e i))
    (ha : ∀ i y, e i (ξ y) = (σ i (a y) : ℂ))
    (h0 : ∀ (f : C(Z,ℂ)) (k : W → ℂ), Continuous k → HasCompactSupport k →
      Tendsto (fun t => ∫ y, f (ξ y) * k (u y - t) ∂ν) atTop
        (𝓝 ((ρT : ℂ) * (∫ z, f z ∂ω) * ∫ w, k w ∂du)))
    (hz : ∀ χ : H →ₜ* Circle, χ ∉ Set.range σ →
      ∀ (f : C(Z,ℂ)) (k : W → ℂ), Continuous k → HasCompactSupport k →
        Tendsto (fun t => ∫ y, f (ξ y) * (χ (a y) : ℂ) * k (u y - t) ∂ν) atTop (𝓝 0))
    (hφ : Continuous φ) (hψ : Continuous ψ) (hk : HasCompactSupport ψ) :
    ∀ P : H × L → ℂ, Continuous P → HasCompactSupport P →
      Tendsto (fun t => ∫ y, P (a y,(D (u y)).2) * (φ ∘ ξ) y * ψ ((D (u y)).1 - t) ∂ν) l
        (𝓝 ((sT : ℂ) * (∑ i, (∫ z : H × L, P z * conj (σ i z.1 : ℂ) ∂dc.prod dℓ) *
          (∫ z, φ z * e i z ∂ω)) * ∫ v, ψ v ∂dt)) := by
  intro P hP hc
  let f : C(Z, ℂ) := ⟨φ, hφ⟩
  have hB : ∀ y, ‖(φ ∘ ξ) y‖ ≤ ‖f‖ := fun y => f.norm_coe_le_norm (ξ y)
  refine torus_expansion dc dℓ D σ (fun i => ∫ z, φ z * e i z ∂ω)
    hsep hs hm hj hl hb hu hA (hφ.measurable.comp hξ) hB ?_ hψ hk hP hc
  intro χ k hkc hkk
  exact torus_box_limit hσ he ha h0 χ (hz χ) f hkc hkk

end Manin
