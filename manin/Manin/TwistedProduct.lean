import Manin.ExceptionalProduct
import Manin.CylinderAction

/-! §3, Lemma 3.3. Pass from the good-place limits and the cylinder
formulas to the full product with the exceptional factors. The two
cylinder calculations use one measure, height and family of subsets. -/

namespace Manin

open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction

variable {Y Z W : Type*} [MeasurableSpace Y] [MeasurableSpace Z] [NormedAddCommGroup W]
    [MeasurableSpace W] [BorelSpace W] {μ : Measure Y} {ν : Measure Z} {dw : Measure W}
    {u : Y → W} {v : Z → W} {E : ℕ → Set Y} {a : ℕ → ℝ} {ξ : Y → ℂ} {χ : Z → ℂ}
    {A B : ℕ → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} {b b₀ : ℂ}

omit [MeasurableSpace W] [BorelSpace W] in
theorem sigmaFinite_of_cylinders (he : CylinderFormula μ u ξ E a A) : SigmaFinite μ := by
  obtain ⟨_,_,hU,hfin,_⟩ := he
  apply Measure.sigmaFinite_of_countable (countable_range E)
  · rintro _ ⟨n,rfl⟩
    exact (hfin n).lt_top
  · simpa only [sUnion_range] using hU

variable [PartialOrder W] [MeasurableAdd₂ W] [IsFiniteMeasure ν]

theorem volumeBoxBound_of_cylinders [ProperSpace W]
    (hu : Measurable u) (hv : Measurable v)
    (he : CylinderFormula μ u (fun _ => 1) E a B) (hl : FiniteVolumeLimit a B dw b₀) :
    VolumeBoxBound (μ.prod ν) (fun p => u p.1 + v p.2) := by
  letI := sigmaFinite_of_cylinders he
  exact volumeBoxBound_prod_add hu hv
    (volumeBoxBound_of_majorants hu (translatedMajorants_of_cylinders hu he hl))

theorem twisted_limit_of_cylinders [IsOrderedAddMonoid W]
    [(atTop : Filter W).IsCountablyGenerated]
    (hu : Measurable u) (hv : Measurable v) (hξ : Measurable ξ) (hn : ∀ y, ‖ξ y‖ ≤ 1)
    (hm : Measurable χ) (hχ : Integrable χ ν)
    (he₀ : CylinderFormula μ u (fun _ => 1) E a B) (hl₀ : FiniteVolumeLimit a B dw b₀)
    (he : CylinderFormula μ u ξ E a A) (hl : FiniteVolumeLimit a A dw b)
    {ψ : W → ℂ} (hc : Continuous ψ) (hk : HasCompactSupport ψ) :
    Tendsto (fun t => ∫ p : Y × Z, ξ p.1 * χ p.2 * ψ (u p.1 + v p.2 - t) ∂μ.prod ν)
      atTop (𝓝 ((∫ z, χ z ∂ν) * (b * ∫ x, ψ x ∂dw))) := by
  letI := sigmaFinite_of_cylinders he₀
  have hb := translatedMajorants_of_cylinders hu he₀ hl₀
  obtain ⟨G,hG,ht⟩ := translated_twist_of_cylinders hu hξ hn hb he hl hc hk
  have h := (preservesBoxLimit_boxOperator hv hχ).2 G _ ht
  rw [boxOperator_mass] at h
  exact h.congr' (Eventually.of_forall fun t =>
    (integral_exceptional_product hu hv hb hc hk hξ hn hm hχ
      (F := G) (fun s => (hG s).symm) t).symm)

end Manin
