import Manin.TorusCoefficient
import Manin.TorusFunctional
import Manin.TorusDensity
import Manin.DenseLimits

/-! Proposition 8.4. Approximate on one compact logarithmic
window, with the same cutoff for both sides of the limit. -/
namespace Manin

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate

variable {Y V H L E : Type*} [MeasurableSpace Y] [CommGroup H] [TopologicalSpace H]
    [T2Space H] [CompactSpace H] [NormedAddCommGroup L] [LocallyCompactSpace L]
    [MeasurableSpace H] [MeasurableSpace L] [OpensMeasurableSpace (H × L)]
    (dc : Measure H) [IsFiniteMeasure dc] (dℓ : Measure L) [IsFiniteMeasureOnCompacts dℓ]
    [Fintype E] (σ : E → H →ₜ* Circle) (P : E → ℂ) (B : ℂ) (sT : ℕ)
    {ν : Measure Y} {A : Y → H × L} {w : V → Y → ℂ} {l : Filter V}

theorem torus_approximation
    (hsep : ∀ x y : H, x ≠ y → ∃ χ : H →ₜ* Circle, χ x ≠ χ y)
    (hA : Measurable A) (hw : ∀ t, Measurable (w t))
    (hcontrol : ∀ b : L → ℝ, Continuous b → HasCompactSupport b → ∃ M : ℝ, ∀ t,
      Integrable (fun y => ‖b (A y).2‖ * ‖w t y‖) ν ∧
      (∫ y, ‖b (A y).2‖ * ‖w t y‖ ∂ν) ≤ M)
    (hmodes : ∀ (χ : H →ₜ* Circle) (g : L → ℂ), Continuous g → HasCompactSupport g →
      Tendsto (fun t => ∫ y, ((χ (A y).1 : ℂ) * g (A y).2) * w t y ∂ν) l
        (𝓝 ((sT : ℂ) * (∑ i, (∫ z : H × L, (χ z.1 : ℂ) * g z.2 *
          conj (σ i z.1 : ℂ) ∂dc.prod dℓ) * P i) * B)))
    {Φ : H × L → ℂ} (hΦ : Continuous Φ) (hc : HasCompactSupport Φ) :
    Tendsto (fun t => ∫ y, Φ (A y) * w t y ∂ν) l
      (𝓝 ((sT : ℂ) * (∑ i, (∫ z : H × L, Φ z * conj (σ i z.1 : ℂ)
        ∂dc.prod dℓ) * P i) * B)) := by
  obtain ⟨b,hb,hk,_,h1⟩ := exists_torus_cutoff hc
  letI : CompactSpace ↥(tsupport b) := isCompact_iff_compactSpace.mp hk
  obtain ⟨M,hM⟩ := hcontrol b hb hk
  obtain ⟨T,hT,ht⟩ := torus_cutoff_functional hA hw hb hM
  obtain ⟨Q,hQ⟩ := exists_torus_coefficient dc dℓ b hb hk σ P B sT
  have htend (f) (hf : f ∈ torusModes H (tsupport b)) :
      Tendsto (fun t => T t f) l (𝓝 (Q f)) := by
    obtain ⟨χ,g,hg,he⟩ := hf
    have hbk : HasCompactSupport (fun z => (b z : ℂ)) :=
      hk.comp_left (g := Complex.ofReal) Complex.ofReal_zero
    have hh := hmodes χ (fun z => g z * (b z : ℂ))
      (hg.mul (Complex.continuous_ofReal.comp hb)) (hbk.mul_left)
    have hm := torusCutoff_product b f (χ := fun c => (χ c : ℂ)) (g := g) he
    simp only [ht,hQ,hm]
    exact hh
  have h := tendsto_of_dense_test_span hT (torus_modes_dense (tsupport b) hsep) htend
    (torusCutoffRestrict b hΦ)
  simpa only [ht,hQ,torusCutoff_restrict b hΦ h1] using h

end Manin
