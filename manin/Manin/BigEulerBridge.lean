import Manin.BigEuler
import Manin.BigLocal
import Manin.BigTestSlab
import Manin.FieldLimit

/-! Proposition 11.1. The Euler factors for the full group and for the
integral fibers use the same critical fields. Evaluate the regularized
operators on the constant test and insert the finite exceptional set
without imposing a nonvanishing condition on those factors. -/

namespace Manin

open MeasureTheory Set IsDedekindDomain Filter Asymptotics
open scoped NumberField

variable {K : Type} [Field K] [NumberField K]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {V : ℕ → HeightOneSpectrum (𝓞 K)}
    {Ω A : Type*} [Finite A] {I D : Ω → ℝ}

theorem big_euler_summable {R : Type*} [Fintype R] [DecidableEq R]
    (F : R → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    (hV : Function.Injective V) (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w)
    {ρ : R → ℝ} (hc : ∀ j, FieldCountInput (primeModulus (F j) S) (ρ j))
    (e : (A ⊕ ℕ) ≃ Ω)
    {X : ℕ → Type} [∀ v, MeasurableSpace (X v)]
    {μ : ∀ v, Measure (X v)} [∀ v, IsFiniteMeasure (μ v)]
    {u : ∀ v, X v → R → ℝ} {ε : ℝ} (hε : 0 < ε) (hu : ∀ v, Measurable (u v))
    (he : LocalEstimate (placeNorm V) ε (fun j => fieldRow (F j) hcov) μ u (fun _ _ => 1))
    (hI : ∀ n, I (e (.inr n)) = (μ n).real univ)
    {ζ : R → Ω → ℝ} (hζ : ∀ j n, ζ j (e (.inr n)) = extensionZeta (F j) (V n)) :
    Summable fun v => ‖bigEulerFactor I ζ v - 1‖ := by
  have hr := fun j => validRow_field (F j) hV hcov (hc j)
  have hi : ∀ n, Integrable (fun _ => (1 : ℂ)) (μ n) := fun _ => integrable_const _
  have hcontact := contactSeries_of_localEstimate (fun n => (one_lt_placeNorm V n).le)
    hr hu hi he
  have hs := summable_mass_errors_of_contacts
    (fun n => (rationalPrimeBelow_prime (V n)).two_le)
    (fun n => rationalPrimeBelow_le_absNorm (V n)) (primeFiber_encard_le_finrank hV)
    hε hcontact
  apply e.summable_iff.mp
  refine Summable.sum _ (summable_of_finite_support (Set.toFinite _)) (hs.congr fun n => ?_)
  rw [boxOperator_mass,rowCorrection_field,integral_const,Complex.real_smul,mul_one]
  have hlocal : Complex.ofReal (bigEulerFactor (J := R) I ζ (e (.inr n))) =
      ((μ n).real univ : ℂ) * (∏ j, (extensionZeta (F j) (V n) : ℂ))⁻¹ := by
    simp only [bigEulerFactor,hI,hζ,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_prod,div_eq_mul_inv]
  rw [← hlocal,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real]
  rfl

variable {J : Type*} [Fintype J] [Nonempty J] (ℓ κ : J → ℝ)

theorem big_base_weight_mass {X : Type*} [MeasurableSpace X]
    (dg : Measure X) {u : X → J → ℝ} (hu : Measurable u) :
    (bigBaseWeight ℓ κ dg u).real univ =
      ∫ x, (Real.exp (∑ j, ℓ j * u x j)) ^ (-bigA ℓ κ) ∂dg := by
  have hm : Measurable (fun x => (Real.exp (∑ j, ℓ j * u x j)) ^ (-bigA ℓ κ)) := by
    simp_rw [← Real.exp_mul]
    exact (show Continuous (fun z : J → ℝ => Real.exp ((∑ j, ℓ j * z j) * (-bigA ℓ κ)))
      by fun_prop).measurable.comp hu
  rw [bigBaseWeight,big_test_mass dg hm (fun _ => Real.rpow_nonneg (Real.exp_pos _).le _)
    MeasurableSet.univ,Measure.restrict_univ]

variable [DecidableEq J]
    (F : J → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    (hV : Function.Injective V) (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w)
    {N : ℕ → Type} [∀ i, Group (N i)] [∀ i, MeasurableSpace (N i)]
    {M : ∀ i, Subgroup (N i)} [∀ i, MeasurableSpace (BigQuotient (M i))]
    (d : ∀ i, BigIntegralBase κ (M i))
    (C : ∀ v, ContactCell F hcov v → Set (N v))

include hV in
theorem big_euler_local (hℓ : ∀ j, 0 < ℓ j)
    (hc : ∀ v i, MeasurableSet (C v i))
    (hd : ∀ v, Pairwise (fun i j => Disjoint (C v i) (C v j)))
    (hw : ∀ v i, ∀ x ∈ C v i, (d v).u x = cellShift F hcov v i)
    (hempty : ∀ v j P, (fieldRow (F j) hcov).degree v P ≠ 1 → C v (some ⟨j,P⟩) = ∅)
    (hunit : ∀ v, C v none = ((d v).K : Set (N v)))
    (ha : (fun v => (d v).η.real (⋃ i, C v i)ᶜ) =O[atTop] (fun v => (placeNorm V v)⁻¹ ^ 2))
    {n : ℕ} (hdim : ∀ _ : J, 1 ≤ n)
    (hb : BranchSums F hcov (fun _ => .trivial) C (fun v => (d v).η)
      (fun _ _ => 1) (fun _ => 1) n)
    (hgood : ∀ v j, j ∈ bigCritical ℓ κ → ∀ P,
      C v (some ⟨j,P⟩) ⊆ bigProjection (M v) ⁻¹' (d v).U)
    {ρ : ↥(bigCritical ℓ κ) → ℝ}
    (hcount : ∀ j : ↥(bigCritical ℓ κ), FieldCountInput (primeModulus (F j.val) S) (ρ j))
    (e : (A ⊕ ℕ) ≃ Ω)
    (hI : ∀ v, I (e (.inr v)) =
      ∫ x, (Real.exp (∑ j, ℓ j * (d v).u x j)) ^ (-bigA ℓ κ) ∂(d v).dg)
    (hD : ∀ v, D (e (.inr v)) =
      ∫ x, (Real.exp (∑ j, ℓ j * bigFiberVector κ (d v) x j)) ^ (-bigA ℓ κ) ∂(d v).dm)
    {ζ : ↥(bigCritical ℓ κ) → Ω → ℝ}
    (hζ : ∀ j v, ζ j (e (.inr v)) = extensionZeta (F j.val) (V v)) :
    (Summable fun v => ‖bigEulerFactor I ζ v - 1‖) ∧
    (Summable fun v => ‖bigEulerFactor D ζ v - 1‖) ∧
    ∀ v, 1 ≤ I (e (.inr v)) ∧ 1 ≤ D (e (.inr v)) := by
  obtain ⟨ε,hε,_,_,hfull,hfiber,hfin,hunit'⟩ :=
    big_local_comparison ℓ κ F hcov d C hℓ hc hd hw hempty hunit ha hdim hb hgood
  haveI hη : ∀ v, IsFiniteMeasure (d v).η := fun v => (d v).finite
  haveI hfull' : ∀ v, IsFiniteMeasure (bigWeighted ℓ κ (d v).η (d v).u) :=
    fun v => big_weighted_finite ℓ κ (d v).η (d v).u hℓ (d v).nonneg
  haveI hfiber' : ∀ v, IsFiniteMeasure (bigBaseWeight ℓ κ (d v).dm (bigFiberVector κ (d v))) :=
    hfin
  have hi (v) : I (e (.inr v)) = (bigWeighted ℓ κ (d v).η (d v).u).real univ := by
    rw [hI,(d v).form,big_weighted_height ℓ κ (d v).u (d v).dg (d v).meas]
    exact (big_base_weight_mass ℓ κ (d v).dg (d v).meas).symm
  have hd' (v) :
      D (e (.inr v)) = (bigBaseWeight ℓ κ (d v).dm (bigFiberVector κ (d v))).real univ := by
    rw [hD,big_base_weight_mass ℓ κ _ (measurable_bigFiberVector κ (d v))]
  refine ⟨big_euler_summable (bigFields ℓ κ F) hV hcov hcount e hε
    (fun v => (bigHeightProjection ℓ κ).continuous.measurable.comp (d v).meas)
    hfull hi hζ,
    big_euler_summable (bigFields ℓ κ F) hV hcov hcount e hε
      (fun v => (bigHeightProjection ℓ κ).continuous.measurable.comp
        (measurable_bigFiberVector κ (d v))) hfiber hd' hζ,?_⟩
  intro v
  rw [hi,hd']
  constructor
  · have hK : bigWeighted ℓ κ (d v).η (d v).u (d v).K = 1 := by
      rw [big_base_weighted ℓ κ (d v).meas (d v).form,withDensity_apply _ (d v).cellMeas]
      have he : ∀ᵐ x ∂(d v).dg.restrict ((d v).K : Set (N v)),
          bigHeightDensity ℓ κ ((d v).u x) = 1 := by
        filter_upwards [ae_restrict_mem (d v).cellMeas] with x hx
        simp [bigHeightDensity,(d v).zero x hx]
      rw [lintegral_congr_ae he,setLIntegral_const,(d v).cellMass,one_mul]
    simpa only [measureReal_def,hK,ENNReal.toReal_one] using
      (measureReal_mono (μ := bigWeighted ℓ κ (d v).η (d v).u)
        (subset_univ ((d v).K : Set (N v))))
  · simpa only [measureReal_def,hunit' v,ENNReal.toReal_one] using
      (measureReal_mono (μ := bigBaseWeight ℓ κ (d v).dm (bigFiberVector κ (d v)))
        (subset_univ {x : M v | (x : N v) ∈ (d v).K}))

end Manin
