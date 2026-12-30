import Manin.RestrictedInput

/-! §3. Conclude the two assertions about volumes on the constructed
restricted product. Both use the same reference sets and local measures.
The original finite operators are explicit local integrals. -/

namespace Manin
open Filter MeasureTheory Topology

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] {Z W : Type*} [MeasurableSpace Z]
    {μ : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasure (μ i)] {S : ∀ i, Set (X i)}
    (hp : ∀ i, μ i (S i) ≠ 0) (hS : ∀ i, MeasurableSet (S i))
    (hs : Summable fun i => ‖(μ i).real (S i) - 1‖)
    [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W] [MeasurableAdd₂ W]
    [PartialOrder W] {u : ∀ i, X i → W} {v : Z → W} {ν : Measure Z} [IsFiniteMeasure ν]
    {dw : Measure W} {b₀ b : ℂ} {χ : ∀ i, X i → ℂ} {η : Z → ℂ}

theorem volumeBoxBound_restricted [ProperSpace W] (hu : ∀ i, Measurable (u i))
    (h0 : ∀ i, ∀ x ∈ S i, u i x = 0) (hv : Measurable v)
    (hl : FiniteVolumeLimit (fun i => (μ i).real (S i))
      (fun i => boxOperator (hu i) (integrable_const (μ := μ i) (1 : ℂ))) dw b₀) :
    VolumeBoxBound ((restrictedMeasure hp hS hs).prod ν)
      (fun p => (∑' i, u i (p.1.val i)) + v p.2) :=
  volumeBoxBound_of_cylinders (measurable_restricted_height hu h0) hv
    (untwisted_cylinderFormula hp hS hs hu h0) hl

theorem twisted_limit_restricted [IsOrderedAddMonoid W]
    [(atTop : Filter W).IsCountablyGenerated] (hu : ∀ i, Measurable (u i))
    (h0 : ∀ i, ∀ x ∈ S i, u i x = 0) (hv : Measurable v)
    (hm : ∀ i, Measurable (χ i)) (hn : ∀ i x, ‖χ i x‖ = 1)
    (h1 : ∀ i, ∀ x ∈ S i, χ i x = 1) (hη : Measurable η) (hi : Integrable η ν)
    (hl₀ : FiniteVolumeLimit (fun i => (μ i).real (S i))
      (fun i => boxOperator (hu i) (integrable_const (μ := μ i) (1 : ℂ))) dw b₀)
    (hl : FiniteVolumeLimit (fun i => (μ i).real (S i))
      (fun i => boxOperator (hu i) (integrable_unit_phase (μ := μ) hm hn i)) dw b)
    {ψ : W → ℂ} (hc : Continuous ψ) (hk : HasCompactSupport ψ) :
    Tendsto (fun t => ∫ p : ↥(restrictedSpace S) × Z,
      (∏' i, χ i (p.1.val i)) * η p.2 * ψ ((∑' i, u i (p.1.val i)) + v p.2 - t)
        ∂(restrictedMeasure hp hS hs).prod ν)
      atTop (𝓝 ((∫ z, η z ∂ν) * (b * ∫ x, ψ x ∂dw))) :=
  twisted_limit_of_cylinders (measurable_restricted_height hu h0) hv
    (measurable_restricted_phase hm h1) (fun y => (norm_restricted_phase h1 hn y).le)
    hη hi (untwisted_cylinderFormula hp hS hs hu h0) hl₀
    (restrictedMeasure_cylinderFormula hp hS hs hu hm (integrable_unit_phase hm hn) h0 h1)
    hl hc hk

end Manin
