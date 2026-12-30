import Manin.RowContacts
import Manin.ContactVolumes
import Manin.ArithmeticRows
import Manin.ExceptionalWeights
import Manin.ResidueFactors

/-! §3, Lemma 3.3. The two first-contact estimates on an enumeration of
finite places suffice once the prime rows and their means are supplied. -/

namespace Manin
open MeasureTheory Filter Set Topology Asymptotics IsDedekindDomain
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {V : ℕ → HeightOneSpectrum (𝓞 K)}
    {I : Type*} [Fintype I] [DecidableEq I]
    {X : ℕ → Type} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasure (μ i)] {S : ∀ i, Set (X i)}
    {ε : ℝ} {u : ∀ i, X i → I → ℝ} {χ : ∀ i, X i → ℂ}
    {J : Type*} [Fintype J] {Z : J → Type*} [∀ j, MeasurableSpace (Z j)]
    {ν : ∀ j, Measure (Z j)} [∀ j, IsFiniteMeasure (ν j)]
    {v : ∀ j, Z j → I → ℝ} {φ ξ : ∀ j, Z j → ℂ} {C : J → ℝ}
    {r₀ r : I → PrimeRow} {c₀ c : I → ℂ}
    (hV : Function.Injective V) (hp : ∀ i, μ i (S i) ≠ 0) (hS : ∀ i, MeasurableSet (S i))
    (hε : 0 < ε)
    (ha : (fun i => (μ i).real (S i) - 1) =O[atTop] (fun i => placeNorm V i ^ (-(1 + ε))))
    (hu : ∀ i, Measurable (u i)) (hn : ∀ i x, 0 ≤ u i x)
    (h0 : ∀ i, ∀ x ∈ S i, u i x = 0) (hv : ∀ j, Measurable (v j))
    (hr₀ : ∀ j, ValidRow (placeNorm V) (r₀ j) (c₀ j))
    (he₀ : LocalEstimate (placeNorm V) ε r₀ μ u (fun _ _ => 1))

include hu hn h0 hv hr₀ he₀

theorem volumeBoxBound_of_rows :
    VolumeBoxBound
      ((restrictedMeasure hp hS (summable_prime_reference_errors hV hε ha)).prod (Measure.pi ν))
      (fun y => (∑' i, u i (y.1.val i)) + ∑ j, v j (y.2 j)) := by
  have hb := volumeBoxBound_of_contacts (ν := Measure.pi ν) (q := placeNorm V) hp hS (fun i => (rationalPrimeBelow_prime (V i)).two_le)
    (fun i => rationalPrimeBelow_le_absNorm (V i)) (primeFiber_encard_le_finrank hV) hε ha
    hu hn h0 (measurable_exceptional_shift hv)
    (contactSeries_of_localEstimate (fun i => (one_lt_placeNorm V i).le) hr₀ hu
      (fun _ => integrable_const _) he₀)
  exact hb

theorem twisted_volume_of_rows
    (hm : ∀ i, Measurable (χ i)) (hχ : ∀ i x, ‖χ i x‖ = 1)
    (h1 : ∀ i, ∀ x ∈ S i, χ i x = 1)
    (hw : ∀ j, Measurable (fun x => φ j x * ξ j x))
    (hξ : ∀ j x, ‖ξ j x‖ = 1) (hφ : ∀ j x, ‖φ j x‖ ≤ C j)
    (hr : ∀ j, ValidRow (placeNorm V) (r j) (c j))
    (he : LocalEstimate (placeNorm V) ε r μ u χ) :
    ∃ b : ℂ, Tendsto (fun n => ∏ i ∈ Finset.range n,
      ((∫ x, χ i x ∂μ i) * rowCorrection (placeNorm V) r i)) atTop (𝓝 b) ∧
      ∀ ψ : (I → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun t => ∫ y : ↥(restrictedSpace S) × (∀ j, Z j),
        (∏' i, χ i (y.1.val i)) * (∏ j, φ j (y.2 j) * ξ j (y.2 j)) *
          ψ ((∑' i, u i (y.1.val i)) + (∑ j, v j (y.2 j)) - t)
          ∂(restrictedMeasure hp hS (summable_prime_reference_errors hV hε ha)).prod (Measure.pi ν))
        atTop (𝓝 ((∏ j, ∫ x, φ j x * ξ j x ∂ν j) * (b * (∏ j, c j) * ∫ x, ψ x))) := by
  have hq := fun i => (one_lt_placeNorm V i).le
  obtain ⟨b,hb,hl⟩ := twisted_volume_of_contacts hp hS
    (fun i => (rationalPrimeBelow_prime (V i)).two_le)
    (fun i => rationalPrimeBelow_le_absNorm (V i)) (primeFiber_encard_le_finrank hV) hε ha
    hu hn h0 (measurable_exceptional_shift hv)
    (contactSeries_of_localEstimate hq hr₀ hu (fun _ => integrable_const _) he₀)
    hm hχ h1 (measurable_exceptional_weight hw) (integrable_exceptional_weight ν hw hξ hφ)
    (contactSeries_of_localEstimate hq hr hu (integrable_unit_phase hm hχ) he)
  refine ⟨b,hb,fun ψ hc hk => ?_⟩
  rw [← integral_exceptional_weight ν φ ξ]
  exact hl ψ hc hk

end Manin
