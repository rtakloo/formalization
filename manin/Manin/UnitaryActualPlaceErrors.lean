import Manin.UnitaryActualVolume
import Manin.PlaceErrors

/-! Corollary 3.4, v1 lines 1591–1616. Use the actual untwisted translated
box bound on the restricted product. The model supplies the place splittings,
the local first-contact law and the local codimension-two estimate. The
two exceptional events have different rates, and only the latter is summed. -/

namespace Manin

open MeasureTheory NumberField IsDedekindDomain Filter Asymptotics
open scoped NumberField ENNReal

variable {F : Type} [Field F] [NumberField F]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {V : ℕ → HeightOneSpectrum (𝓞 F)}
    {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] (K : I → Type)
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Algebra F (K i)]
    (hV : Function.Injective V) (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w)
    {X : ℕ → Type} [∀ n, MeasurableSpace (X n)]
    {μ : ∀ n, Measure (X n)} [∀ n, IsFiniteMeasure (μ n)] {R : ∀ n, Set (X n)}
    {u : ∀ n, X n → I → ℝ}
    {Z : (↥S ⊕ T) → Type*} [∀ s, MeasurableSpace (Z s)]
    {ν : ∀ s, Measure (Z s)} [∀ s, IsFiniteMeasure (ν s)] {v : ∀ s, Z s → I → ℝ}
    (hp : ∀ n, μ n (R n) ≠ 0) (hR : ∀ n, MeasurableSet (R n))
    (href : (fun n ↦ (μ n).real (R n) - 1) =O[atTop] (fun n ↦ (placeNorm V n)⁻¹ ^ 2))
    (hu : ∀ n, Measurable (u n)) (hn : ∀ n x, 0 ≤ u n x)
    (h0 : ∀ n, ∀ x ∈ R n, u n x = 0) (hv : ∀ s, Measurable (v s))
    (hg : ∀ i, NarrowGRS (primeModulus (K i) S))
    (he₀ : LocalEstimate (placeNorm V) (1 / 2) (fun i ↦ fieldRow (K i) hcov) μ u
      (fun _ _ ↦ 1))

include hu hn h0 hv hg he₀ in
/-- The constants for good places are uniform in the translates of the
fixed bounded set. For the exceptional places the constant may depend on
the place. The bad reductions are supplied for one fixed closed subset. -/
theorem unitary_actual_place_errors
    {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)]
    {η : ∀ n, Measure (Y n)} [∀ n, SFinite (η n)] {b : ∀ n, Y n → I → ℝ}
    {W : (↥S ⊕ T) → Type*} [∀ s, MeasurableSpace (W s)]
    {τ : ∀ s, Measure (W s)} [∀ s, SFinite (τ s)] {d : ∀ s, W s → I → ℝ}
    (e : ∀ n, (↥(restrictedSpace R) × (∀ s, Z s)) ≃ᵐ (X n × Y n))
    (f : ∀ s, (↥(restrictedSpace R) × (∀ s, Z s)) ≃ᵐ (Z s × W s))
    (he : ∀ n, ((restrictedMeasure hp hR (summable_prime_reference_errors hV
      (by norm_num : 0 < (1 / 2 : ℝ)) (isBigO_placeNorm_of_inv_sq href))).prod
        (Measure.pi ν)).map (e n) = (μ n).prod (η n))
    (hf : ∀ s, ((restrictedMeasure hp hR (summable_prime_reference_errors hV
      (by norm_num : 0 < (1 / 2 : ℝ)) (isBigO_placeNorm_of_inv_sq href))).prod
        (Measure.pi ν)).map (f s) = (ν s).prod (τ s))
    (hecoord : ∀ n y, (e n y).1 = y.1.val n) (hfcoord : ∀ s y, (f s y).1 = y.2 s)
    (hes : ∀ n y z, (∑' k, u k (((e n).symm (y, z)).1.val k)) +
      ∑ s, v s (((e n).symm (y, z)).2 s) = u n y + b n z)
    (hfs : ∀ s y z, (∑' k, u k (((f s).symm (y, z)).1.val k)) +
      ∑ i, v i (((f s).symm (y, z)).2 i) = v s y + d s z)
    (hν : ∀ s, ν s ≠ 0) {B : Set (I → ℝ)} (hB : Bornology.IsBounded B)
    {Ω : ∀ n, Set (X n)} (hΩ : ∀ n, MeasurableSet (Ω n))
    (hbad : (fun n ↦ (μ n).real (Ω n)) =O[atTop] (fun n ↦ (placeNorm V n)⁻¹ ^ 2)) :
    let m := (restrictedMeasure hp hR (summable_prime_reference_errors hV
      (by norm_num : 0 < (1 / 2 : ℝ)) (isBigO_placeNorm_of_inv_sq href))).prod (Measure.pi ν)
    let H := fun y : ↥(restrictedSpace R) × (∀ s, Z s) ↦
      (∑' k, u k (y.1.val k)) + ∑ s, v s (y.2 s)
    (∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ n (A : Set (X n)), MeasurableSet A → ∀ t,
      m {y | y.1.val n ∈ A ∧ H y - t ∈ B} ≤ μ n A * M) ∧
    (∀ s, ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ (A : Set (Z s)), MeasurableSet A → ∀ t,
      m {y | y.2 s ∈ A ∧ H y - t ∈ B} ≤ ν s A * M) ∧
    (∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop, ∀ t,
      m.real {y | y.1.val n ∉ R n ∧ H y - t ∈ B} ≤ D * (placeNorm V n)⁻¹) ∧
    (∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop, ∀ t,
      m.real {y | y.1.val n ∈ Ω n ∧ H y - t ∈ B} ≤ D * (placeNorm V n)⁻¹ ^ 2) ∧
    (∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ t,
      m (⋃ n ≥ N, {y | y.1.val n ∈ Ω n ∧ H y - t ∈ B}) < δ) ∧
    Summable (fun n ↦ ‖(μ n).real (R n) - 1‖) := by
  intro m H
  have hε : 0 < (1 / 2 : ℝ) := by norm_num
  have ha := isBigO_placeNorm_of_inv_sq href
  have hb : VolumeBoxBound m H :=
    unitary_actual_volume_bound K hV hcov hp hR hε ha hu hn h0 hv hg he₀
  have hH : Measurable H :=
    ((measurable_restricted_height hu h0).comp measurable_fst).add
      ((measurable_exceptional_shift hv).comp measurable_snd)
  have hpos : ∀ n, 0 < μ n (R n) := fun n ↦ pos_iff_ne_zero.mpr (hp n)
  have hsum := summable_prime_reference_errors hV hε ha
  refine ⟨?_, ?_, ?_, ?_, ?_, hsum⟩
  · simpa only [hecoord] using uniform_place_boxes e he hes hH hb hpos
      (tendsto_reference_mass_of_summable hsum) h0 hB
  · intro s
    obtain ⟨r, hr⟩ := hB.subset_closedBall 0
    obtain ⟨M, hM, h⟩ := exceptional_place_bound (f s) (hf s) (hfs s) hH hb
      (hν s) (hv s) r
    refine ⟨M, hM, fun A hA t ↦ (measure_mono ?_).trans (h A hA t)⟩
    rintro y ⟨hy, hy'⟩
    exact ⟨by simpa only [hfcoord] using hy,
      by simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hr hy'⟩
  · simpa only [hecoord] using uniform_nonintegral_mass e he hpos K hcov hV
      hes hH hb h0 hB hu hR href he₀
  · simpa only [hecoord] using uniform_place_error e he hes hH hb hpos h0 hB
      hsum hΩ (fun n ↦ sq_nonneg _) hbad
  · intro δ hδ
    simpa only [hecoord] using uniform_deletion_tail_of_inv_sq e he hes hH hb hpos hV
      href h0 hB hΩ hbad δ hδ

end Manin
