import Manin.BigCoefficient
import Manin.BigCriticalIndex
import Manin.BigLogAngular

/-! Proposition 11.1. Specialize the orthant argument to the original
critical-index subtype. The original lower bounds suffice even when
some logarithmic coordinates are negative. -/
namespace Manin
open MeasureTheory Filter Topology

variable {ι J G : Type*} [Fintype J] [Nonempty J] [MeasurableSpace G]
    (ℓ κ : J → ℝ) {μ : Measure G} {H : G → ℝ} {u : G → J → ℝ}
    (hℓ : ∀ j, 0 < ℓ j) (hH : ∀ y, 0 < H y) (hm : Measurable H)
    (hu : Measurable u) (hr : ∀ j, ∃ r : ℝ, ∀ g, r ≤ u g j)
    (hh : ∀ g, Real.log (H g) = ∑ j, ℓ j * u g j)
    (hb : VolumeBoxBound (bigTilt μ H (bigA ℓ κ)) (fun g => bigHeightProjection ℓ κ (u g)))

include hℓ hH hm hu hr hh hb

theorem big_projected_test {φ : G → ℝ} {A : ℝ}
    (hf : Measurable φ) (hc : ∃ C : ℝ, ∀ y, ‖φ y‖ ≤ C)
    (ht : ∀ ψ : (↥(bigCritical ℓ κ) → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun z => ∫ g, (φ g : ℂ) * ψ (bigHeightProjection ℓ κ (u g) - z)
        ∂bigTilt μ H (bigA ℓ κ)) atTop (𝓝 ((A : ℂ) * ∫ x, ψ x))) :
    BigTestAngular μ H φ (bigA ℓ κ) (bigB ℓ κ) (A * bigSliceMass ℓ κ) := by
  let e := bigCriticalIndex ℓ κ hℓ
  obtain ⟨r,hr'⟩ := big_projection_lower κ hℓ hr
  have hu' := (big_index_volume e).measurable.comp
    ((bigHeightProjection ℓ κ).continuous.measurable.comp hu)
  have h := big_log_angular (fun j => bigWeights ℓ κ (e j)) (fun j => hℓ (e j))
    hH hm hu' (r := fun j => r (e j)) (fun g j => hr' g (e j))
    (fun g => (hh g).trans (big_index_height ℓ κ hℓ (u g)).symm)
    (big_index_boxes e hb) hf hc (big_index_translated e ht)
  rw [e.prod_comp (bigWeights ℓ κ), Nat.sub_add_cancel (bigB_pos κ hℓ)] at h
  exact h

theorem big_projected_input {ρ : ↥(bigCritical ℓ κ) → ℝ} {ζ : ↥(bigCritical ℓ κ) → ι → ℝ}
    {I : ι → ℝ} (hI : ∀ v, 0 < I v)
    (he : Summable fun v => ‖bigEulerFactor I ζ v - 1‖)
    (ht : ∀ ψ : (↥(bigCritical ℓ κ) → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun z => ∫ g, ψ (bigHeightProjection ℓ κ (u g) - z) ∂bigTilt μ H (bigA ℓ κ))
        atTop (𝓝 ((bigLeading ρ I ζ : ℂ) * ∫ x, ψ x))) :
    BigAngularInput ℓ κ ρ ζ I μ H := by
  refine ⟨hH,hm,hI,he,?_,?_⟩
  · let e := bigCriticalIndex ℓ κ hℓ
    obtain ⟨r,hr'⟩ := big_projection_lower κ hℓ hr
    have hu' := (big_index_volume e).measurable.comp
      ((bigHeightProjection ℓ κ).continuous.measurable.comp hu)
    have h := big_slab_of_boxes (fun j => bigWeights ℓ κ (e j)) (fun j => hℓ (e j))
      hu' (r := fun j => r (e j)) (fun g j => hr' g (e j))
      (fun g => (hh g).trans (big_index_height ℓ κ hℓ (u g)).symm)
      (big_index_boxes e hb)
    rwa [Nat.sub_add_cancel (bigB_pos κ hℓ)] at h
  · have h := big_projected_test ℓ κ hℓ hH hm hu hr hh hb (φ := fun _ => 1)
      measurable_const ⟨1,fun _ => le_of_eq norm_one⟩ (A := bigLeading ρ I ζ)
      (by simpa only [Complex.ofReal_one,one_mul] using ht)
    intro q hq hk
    simpa only [one_mul,Real.rpow_def_of_pos (hH _),mul_comm _ (-bigA ℓ κ)] using h q hq hk

end Manin
