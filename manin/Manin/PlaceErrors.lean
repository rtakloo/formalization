import Manin.DeletionTail
import Manin.NonIntegral

/-! Corollary 3.4. The same constant controls all translated boxes.
The estimate of order one over q does not imply a summable tail. -/

namespace Manin

open MeasureTheory Filter Asymptotics IsDedekindDomain
open scoped ENNReal NumberField

variable {X W : Type*} [MeasurableSpace X] [NormedAddCommGroup W]
    [MeasurableSpace W] [BorelSpace W] {ν : Measure X} {u : X → W}
    {Y : ℕ → Type} {Z : ℕ → Type*} [∀ v, MeasurableSpace (Y v)]
    [∀ v, MeasurableSpace (Z v)] {μ : ∀ v, Measure (Y v)} [∀ v, IsFiniteMeasure (μ v)]
    {η : ∀ v, Measure (Z v)} [∀ v, SFinite (η v)]
    {a : ∀ v, Y v → W} {b : ∀ v, Z v → W} {L Ω : ∀ v, Set (Y v)}
    (e : ∀ v, X ≃ᵐ (Y v × Z v)) (he : ∀ v, ν.map (e v) = (μ v).prod (η v))
    (hs : ∀ v y z, u ((e v).symm (y,z)) = a v y + b v z)
    (hu : Measurable u) (hb : VolumeBoxBound ν u) (hp : ∀ v, 0 < μ v (L v))
    (ha : ∀ v, ∀ y ∈ L v, a v y = 0) {B : Set W} (hB : Bornology.IsBounded B)

include he hs hu hb hp ha hB in
theorem uniform_place_error (hL : Summable (fun v => ‖(μ v).real (L v) - 1‖))
    (hΩ : ∀ v, MeasurableSet (Ω v)) {r : ℕ → ℝ} (hr : ∀ v, 0 ≤ r v)
    (hbad : (fun v => (μ v).real (Ω v)) =O[atTop] r) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ v in atTop, ∀ t,
      ν.real {x | (e v x).1 ∈ Ω v ∧ u x - t ∈ B} ≤ D * r v := by
  obtain ⟨M,hM,h⟩ := uniform_place_boxes e he hs hu hb hp
    (tendsto_reference_mass_of_summable hL) ha hB
  obtain ⟨C,hC,hc⟩ := hbad.exists_nonneg
  refine ⟨C * M.toReal,mul_nonneg hC ENNReal.toReal_nonneg,?_⟩
  filter_upwards [hc.bound] with v hv t
  simp only [Real.norm_of_nonneg measureReal_nonneg,Real.norm_of_nonneg (hr v)] at hv
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) hM)
    (h v _ (hΩ v) t)).trans ?_
  rw [ENNReal.toReal_mul,mul_right_comm C]
  exact mul_le_mul_of_nonneg_right hv ENNReal.toReal_nonneg

variable {K : Type} [Field K] [NumberField K]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {V : ℕ → HeightOneSpectrum (𝓞 K)}
    {I : Type*} [Fintype I] [DecidableEq I]
    (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w)

include he hp in
theorem uniform_nonintegral_mass (hV : Function.Injective V)
    {u : X → I → ℝ} {a : ∀ v, Y v → I → ℝ} {b : ∀ v, Z v → I → ℝ}
    (hs : ∀ v y z, u ((e v).symm (y,z)) = a v y + b v z)
    (hu : Measurable u) (hb : VolumeBoxBound ν u)
    (ha : ∀ v, ∀ y ∈ L v, a v y = 0) {B : Set (I → ℝ)} (hB : Bornology.IsBounded B)
    (hm : ∀ v, Measurable (a v)) (hL : ∀ v, MeasurableSet (L v))
    (href : (fun v => (μ v).real (L v) - 1) =O[atTop] (fun v => (placeNorm V v)⁻¹ ^ 2))
    (hest : LocalEstimate (placeNorm V) (1 / 2) (fun j => fieldRow (F j) hcov) μ a
      (fun _ _ => 1)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ v in atTop, ∀ t,
      ν.real {x | (e v x).1 ∉ L v ∧ u x - t ∈ B} ≤ D * (placeNorm V v)⁻¹ := by
  have hl := (summable_of_isBigO_nat (summable_inv_placeNorm_sq hV) href).norm
  exact uniform_place_error (Ω := fun v => (L v)ᶜ) e he hs hu hb hp ha hB hl
    (fun v => (hL v).compl) (fun v => inv_nonneg.mpr (zero_le_one.trans
      (one_lt_placeNorm V v).le)) (nonintegral_mass_of_localEstimate F hcov hm hL href hest)

end Manin
