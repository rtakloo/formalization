import Manin.PadicTangentMap

/-! Lemma 6.3. Transfer the full disk law to the tangents with
values in the zero fiber. The normal coordinate is unchanged. -/
namespace Manin
open MeasureTheory Set
open scoped ENNReal

variable {p d : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]] [OpensMeasurableSpace ℤ_[p]]
    {σ : Measure ℤ_[p]} [IsProbabilityMeasure σ] {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {V : Set X}

theorem padic_full_disk_law
    (F : ↥(localDiskDomain (PadicInt.toZMod : ℤ_[p] →+* ZMod p) d) → X)
    (hF : Measurable F)
    (E : ↥((univ : Set (PadicTangents p d)) ×ˢ {z : ℤ_[p] | PadicInt.toZMod z = 0}) → ↥V)
    (he : ∀ q, (E q).val = F (padicTangentMap p d q))
    {ρ : ↥(localDiskDomain (PadicInt.toZMod : ℤ_[p] →+* ZMod p) d) → ℝ≥0∞}
    (hρ : ∀ q, ρ q = 1)
    (hlaw : (((localDiskProduct σ d).comap (Subtype.val :
      ↥(localDiskDomain (PadicInt.toZMod : ℤ_[p] →+* ZMod p) d) → _)).withDensity ρ).map F =
        μ.restrict V) :
    (((padicTangentMeasure σ d).prod σ).comap
      (Subtype.val : ↥((univ : Set (PadicTangents p d)) ×ˢ {z : ℤ_[p] | PadicInt.toZMod z = 0}) → _)).map
        (fun q => (E q).val) = μ.restrict V := by
  have h : ρ = 1 := funext hρ
  rw [h,withDensity_one] at hlaw
  have e : (fun q => (E q).val) = F ∘ padicTangentMap p d := funext he
  rw [e,← Measure.map_map hF (padic_tangent_map σ d).measurable,
    (padic_tangent_map σ d).map_eq,hlaw]

end Manin
