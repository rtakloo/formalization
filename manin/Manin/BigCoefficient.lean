import Manin.BigTest
import Manin.BigApplication

/-! Theorem 10.1. A common set of critical primes and zeta factors
for the full group and for all the fibers. The input to the volume
calculation is the translated angular limit and a uniform slab bound. -/
namespace Manin
open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {ι J G : Type*} [Fintype J] [Nonempty J] [MeasurableSpace G]
    (ℓ κ : J → ℝ) (ρ : ↥(bigCritical ℓ κ) → ℝ)
    (ζ : ↥(bigCritical ℓ κ) → ι → ℝ) (I : ι → ℝ)
    (μ : Measure G) (H : G → ℝ)

noncomputable def bigWeights (j : ↥(bigCritical ℓ κ)) : ℝ := ℓ j
noncomputable def bigCoefficient : ℝ := bigConstant (bigA ℓ κ) (bigWeights ℓ κ) ρ I ζ
noncomputable def bigSliceMass : ℝ :=
  1 / ((Nat.factorial (bigB ℓ κ - 1) : ℝ) * ∏ j, bigWeights ℓ κ j)

structure BigAngularInput : Prop where
  pos : ∀ g, 0 < H g
  meas : Measurable H
  integral : ∀ v, 0 < I v
  summable : Summable fun v => ‖bigEulerFactor I ζ v - 1‖
  slab : ∃ M, 0 ≤ M ∧ BigSlabBound μ (fun g => Real.log (H g)) (bigA ℓ κ) (bigB ℓ κ) M
  angular : BigAngularTests μ (fun g => Real.log (H g)) (bigA ℓ κ) (bigB ℓ κ)
    (bigLeading ρ I ζ * bigSliceMass ℓ κ)

theorem big_critical_card : Fintype.card ↥(bigCritical ℓ κ) = bigB ℓ κ :=
  Fintype.card_coe _

variable {ℓ κ ρ ζ I μ H}
    (hℓ : ∀ j, 0 < ℓ j) (hκ : ∀ j, 0 < κ j) (hρ : ∀ j, 0 < ρ j)
    (hζ : ∀ j v, 0 < ζ j v) (h : BigAngularInput ℓ κ ρ ζ I μ H)

include hℓ hκ hρ hζ h

theorem big_coefficient_volume :
    (∀ B, μ (bigBall H B) ≠ ∞) ∧ 0 < bigCoefficient ℓ κ ρ ζ I ∧
    Tendsto (fun B => μ.real (bigBall H B) / bigScale (bigA ℓ κ) (bigB ℓ κ) B)
      atTop (𝓝 (bigCoefficient ℓ κ ρ ζ I)) := by
  obtain ⟨M,hM,hs⟩ := h.slab
  have hv := h.angular
  rw [← big_critical_card] at hs hv
  have hsimp : bigSliceMass ℓ κ =
      1 / ((Nat.factorial (Fintype.card ↥(bigCritical ℓ κ) - 1) : ℝ) * ∏ j, bigWeights ℓ κ j) := by
    rw [big_critical_card]; rfl
  obtain ⟨hf,hp,ht,_⟩ := big_volume_asymptotic h.pos h.meas (bigA_pos hℓ hκ)
    (fun j => show 0 < bigWeights ℓ κ j from hℓ j) hρ h.integral hζ h.summable hsimp hM hs hv
  rw [big_critical_card] at ht
  exact ⟨fun B => (hf B).ne,hp,ht⟩

theorem big_coefficient_ratio {N : Type*} [MeasurableSpace N] {ν : Measure N}
    {L : N → ℝ} {T : ι → ℝ} (ht : BigAngularInput ℓ κ ρ ζ T ν L) :
    HasProd (fun v => T v / I v) (bigCoefficient ℓ κ ρ ζ T / bigCoefficient ℓ κ ρ ζ I) :=
  big_constant_comparison (bigA_pos hℓ hκ)
    (fun j => show 0 < bigWeights ℓ κ j from hℓ j) hρ h.integral hζ h.summable ht.integral ht.summable

theorem big_coefficient_test {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (v : ι) {π : G → X} (hπ : Measurable π)
    {f : X → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x)
    (P : Measure X) [IsProbabilityMeasure P]
    (hw : ∃ T : ι → ℝ, (∀ w, w ≠ v → T w = I w) ∧ T v = I v * (∫ x, f x ∂P) ∧
      BigTestAngular μ H (fun g => f (π g)) (bigA ℓ κ) (bigB ℓ κ)
        (bigLeading ρ T ζ * bigSliceMass ℓ κ)) :
    Tendsto (fun B => (∫ g in bigBall H B, f (π g) ∂μ) / μ.real (bigBall H B))
      atTop (𝓝 (∫ x, f x ∂P)) := by
  obtain ⟨T,ht,htv,hw⟩ := hw
  obtain ⟨M,hM,hs⟩ := h.slab
  have hv := h.angular
  rw [← big_critical_card] at hs hv hw
  have hsimp : bigSliceMass ℓ κ =
      1 / ((Nat.factorial (Fintype.card ↥(bigCritical ℓ κ) - 1) : ℝ) * ∏ j, bigWeights ℓ κ j) := by
    rw [big_critical_card]; rfl
  exact big_compact_test_limit h.pos h.meas (bigA_pos hℓ hκ)
    (fun j => show 0 < bigWeights ℓ κ j from hℓ j) hρ h.integral hζ h.summable hsimp
    hM hs hv v hπ hf hk hn P ht htv hw

end Manin
