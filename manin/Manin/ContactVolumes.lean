import Manin.ContactSeries

/-! §3, Lemma 3.3. For an enumeration of good places, deduce the
uniform bound and translated integral limit from the local and series
data. The exceptional places are grouped into one finite factor. -/

namespace Manin
open MeasureTheory Filter Set Topology Asymptotics

variable {I : Type*} [Fintype I] {X : ℕ → Type} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasure (μ i)] {S : ∀ i, Set (X i)}
    {p : ℕ → ℕ} {q : ℕ → ℝ} {d : ℕ} {ε : ℝ}
    {u : ∀ i, X i → I → ℝ} {χ : ∀ i, X i → ℂ}
    {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsFiniteMeasure ν]
    {v : Z → I → ℝ} {η : Z → ℂ} {c₀ c : ℂ} {D₀ D : ℕ → ℂ}
    (hp : ∀ i, μ i (S i) ≠ 0) (hS : ∀ i, MeasurableSet (S i))
    (h2 : ∀ v, 2 ≤ p v) (hq : ∀ v, (p v : ℝ) ≤ q v)
    (hd : ∀ n, {v | p v = n}.encard ≤ d) (hε : 0 < ε)
    (ha : (fun i => (μ i).real (S i) - 1) =O[atTop] (fun v => q v ^ (-(1 + ε))))
    (hu : ∀ i, Measurable (u i)) (hn : ∀ i x, 0 ≤ u i x)
    (h0 : ∀ i, ∀ x ∈ S i, u i x = 0) (hv : Measurable v)
    (hB : ContactSeries q ε
      (fun i => boxOperator (hu i) (integrable_const (μ := μ i) (1 : ℂ))) c₀ D₀)

include hn h0 hv hB

theorem volumeBoxBound_of_contacts :
    VolumeBoxBound
      ((restrictedMeasure hp hS (summable_reference_errors h2 hq hd hε ha)).prod ν)
      (fun y => (∑' i, u i (y.1.val i)) + v y.2) := by
  have hs := summable_reference_errors h2 hq hd hε ha
  obtain ⟨_,_,hl⟩ := finiteVolumeLimit_of_contacts h2 hq hd hε (reference_mass_pos hp) hs
    hu hn (χ := fun _ _ => 1) (fun _ => measurable_const) (fun _ => integrable_const _) hB
  exact volumeBoxBound_restricted hp hS hs hu h0 hv hl

/-- The product is grouped place by place. In particular c = 0 gives
vanishing without a nonvanishing assumption on any local integral. -/
theorem twisted_volume_of_contacts
    (hm : ∀ i, Measurable (χ i)) (hχ : ∀ i x, ‖χ i x‖ = 1)
    (h1 : ∀ i, ∀ x ∈ S i, χ i x = 1) (hη : Measurable η) (hi : Integrable η ν)
    (hA : ContactSeries q ε
      (fun i => boxOperator (hu i) (integrable_unit_phase (μ := μ) hm hχ i)) c D) :
    ∃ b : ℂ, Tendsto (fun n => ∏ i ∈ Finset.range n, ((∫ x, χ i x ∂μ i) * D i))
        atTop (𝓝 b) ∧
      ∀ ψ : (I → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun t => ∫ y : ↥(restrictedSpace S) × Z,
        (∏' i, χ i (y.1.val i)) * η y.2 * ψ ((∑' i, u i (y.1.val i)) + v y.2 - t)
          ∂(restrictedMeasure hp hS (summable_reference_errors h2 hq hd hε ha)).prod ν)
        atTop (𝓝 ((∫ z, η z ∂ν) * (b * c * ∫ x, ψ x))) := by
  letI := center_countably_generated I
  have hs := summable_reference_errors h2 hq hd hε ha
  obtain ⟨_,_,hl₀⟩ := finiteVolumeLimit_of_contacts h2 hq hd hε (reference_mass_pos hp) hs
    hu hn (χ := fun _ _ => 1) (fun _ => measurable_const) (fun _ => integrable_const _) hB
  obtain ⟨b,ht,hl⟩ := finiteVolumeLimit_of_contacts h2 hq hd hε (reference_mass_pos hp) hs
    hu hn hm (integrable_unit_phase hm hχ) hA
  exact ⟨b,ht,fun ψ hc hk =>
    twisted_limit_restricted hp hS hs hu h0 hv hm hχ h1 hη hi hl₀ hl hc hk⟩

end Manin
