import Manin.PlaceData
import Manin.PeyreMass

/-! Section 6. Positivity and existence of the product of normalized local
masses from the untwisted first-contact estimates at good places. -/

namespace Manin

open MeasureTheory Set IsDedekindDomain
open scoped NumberField NNReal

variable {Ω : Type*} {Y : Ω → Type*} [∀ v, MeasurableSpace (Y v)]
    {m : ∀ v, Measure (Y v)} [∀ v, IsFiniteMeasure (m v)]

/-- Finite exceptional factors are included in the unordered product. -/
theorem nil_mass_of_good_errors {A : Type*} [Finite A] (hm : ∀ v, m v ≠ 0)
    (e : (A ⊕ ℕ) ≃ Ω)
    (hs : Summable fun n : ℕ => ‖(m (e (.inr n))).real univ - 1‖) :
    ∃ M : ℝ≥0, 0 < M ∧ HasProd (fun v => (m v).real univ) (M : ℝ) := by
  have ha : Summable fun v => ‖(m v).real univ - 1‖ := by
    apply e.summable_iff.mp
    exact Summable.sum _ (summable_of_finite_support (Set.toFinite _)) hs
  have hp (v : Ω) : 0 < (m v).real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (hm v)) (measure_ne_top _ _)
  have hl : Summable fun v => Real.log ((m v).real univ) := by
    simpa only [add_sub_cancel] using Real.summable_log_one_add_of_summable ha.of_norm
  let a := ∑' v, Real.log ((m v).real univ)
  refine ⟨⟨Real.exp a, (Real.exp_pos a).le⟩, ?_, Real.hasProd_of_hasSum_log hp hl.hasSum⟩
  exact Real.exp_pos a

variable {K : Type} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}
    {V : ℕ → HeightOneSpectrum (𝓞 K)} {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T]
    {ρ : I → ℝ} {X : ℕ → Type} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasure (μ i)] {R : ∀ i, Set (X i)}
    {u : ∀ i, X i → I → ℝ}

/-- The normalization at a good place is precisely the row correction.
The constant-test mass estimate therefore controls the absolute deviations. -/
theorem nil_mass_of_places (hm : ∀ v, m v ≠ 0)
    (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    (hV : Function.Injective V) (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w)
    (e : ((↥S ⊕ T) ⊕ ℕ) ≃ Ω)
    (hc : ∀ j, FieldCountInput (primeModulus (F j) S) (ρ j))
    (hu : ∀ i, Measurable (u i))
    (hg : PlaceData F hcov (fun _ => .trivial) μ R u (fun _ _ => 1))
    (hlocal : ∀ n, ((m (e (.inr n))).real univ : ℂ) =
      (boundaryZeta (S := S) (T := T) (V := V) F (.inr n))⁻¹ * ∫ _x, (1 : ℂ) ∂μ n) :
    ∃ M : ℝ≥0, 0 < M ∧ HasProd (fun v => (m v).real univ) (M : ℝ) := by
  have he := (localInputs_of_placeData F hcov (fun _ => .trivial) hV
    (fun _ => True.intro) hu (fun _ => measurable_const) (fun _ _ => norm_one) hg).2.2.2.1
  have hr := fun j => validRow_field (F j) hV hcov (hc j)
  have hi : ∀ i, Integrable (fun _ => (1 : ℂ)) (μ i) := fun _ => integrable_const _
  have hcontact := contactSeries_of_localEstimate (fun i => (one_lt_placeNorm V i).le)
    hr hu hi he
  have hs := summable_mass_errors_of_contacts
    (fun i => (rationalPrimeBelow_prime (V i)).two_le)
    (fun i => rationalPrimeBelow_le_absNorm (V i)) (primeFiber_encard_le_finrank hV)
    (by norm_num : (0 : ℝ) < 1 / 2) hcontact
  refine nil_mass_of_good_errors hm e (hs.congr fun n => ?_)
  rw [boxOperator_mass, rowCorrection_field, mul_comm]
  change ‖(boundaryZeta (S := S) (T := T) (V := V) F (.inr n))⁻¹ *
    (∫ _x, (1 : ℂ) ∂μ n) - 1‖ = _
  rw [← hlocal n, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]

end Manin
