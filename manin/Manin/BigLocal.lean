import Manin.BigBase
import Manin.BigCriticalMass

/-! Sections 10–11. The same positive exponent works for both projected
laws and the weighted mass of the exceptional base. The hypotheses
concerning the cells are on the original anticanonical measures. -/
namespace Manin
open MeasureTheory Set IsDedekindDomain Filter Asymptotics
open scoped NumberField

variable {K : Type} [Field K] [NumberField K]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {V : ℕ → HeightOneSpectrum (𝓞 K)}
    {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    (ℓ κ : J → ℝ)
    (F : J → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w)
    {N : ℕ → Type} [∀ i, Group (N i)] [∀ i, MeasurableSpace (N i)]
    {M : ∀ i, Subgroup (N i)} [∀ i, MeasurableSpace (BigQuotient (M i))]
    (d : ∀ i, BigIntegralBase κ (M i))
    (C : ∀ v, ContactCell F hcov v → Set (N v))

theorem big_local_comparison (hℓ : ∀ j, 0 < ℓ j)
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
      C v (some ⟨j,P⟩) ⊆ bigProjection (M v) ⁻¹' (d v).U) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧
      (fun v => (bigWeighted ℓ κ (d v).η (d v).u).real (bigProjection (M v) ⁻¹' (d v).U)ᶜ)
        =O[atTop] (fun v => placeNorm V v ^ (-(1+ε))) ∧
      LocalEstimate (placeNorm V) ε (fun j : ↥(bigCritical ℓ κ) => fieldRow (F j.val) hcov)
        (fun v => bigWeighted ℓ κ (d v).η (d v).u)
        (fun v x => bigHeightProjection ℓ κ ((d v).u x)) (fun _ _ => 1) ∧
      LocalEstimate (placeNorm V) ε (fun j : ↥(bigCritical ℓ κ) => fieldRow (F j.val) hcov)
        (fun i => bigBaseWeight ℓ κ (d i).dm (bigFiberVector κ (d i)))
        (fun i x => bigHeightProjection ℓ κ (bigFiberVector κ (d i) x)) (fun _ _ => 1) ∧
      (∀ i, IsFiniteMeasure (bigBaseWeight ℓ κ (d i).dm (bigFiberVector κ (d i)))) ∧
      (∀ i, bigBaseWeight ℓ κ (d i).dm (bigFiberVector κ (d i))
        {x : M i | (x : N i) ∈ (d i).K} = 1) := by
  haveI hη : ∀ v, IsFiniteMeasure (d v).η := fun v => (d v).finite
  have href (v) : (d v).η.real (C v none) = 1 := by
    rw [hunit,(d v).form,measureReal_def,bumpMeasure,withDensity_apply _ (d v).cellMeas]
    have he : ∀ᵐ x ∂(d v).dg.restrict ((d v).K : Set (N v)),
        ENNReal.ofReal (Real.exp (-(∑ j, κ j * (d v).u x j))) = 1 := by
      filter_upwards [ae_restrict_mem (d v).cellMeas] with x hx
      simp [(d v).zero x hx]
    rw [lintegral_congr_ae he,setLIntegral_const,(d v).cellMass,one_mul,ENNReal.toReal_one]
  have hi (v) (k : ContactCell (bigFields ℓ κ F) hcov v) :
      C v (bigRetain ℓ κ F hcov v k) ⊆ bigProjection (M v) ⁻¹' (d v).U := by
    rcases k with _ | ⟨j,P⟩
    · rw [bigRetain,hunit]
      exact fun x hx => (d v).base x hx
    · exact hgood v j.val j.property P
  obtain ⟨ε,hε,hε',hbad,he⟩ := big_critical_mass ℓ κ F hcov C hℓ
    (fun v => (d v).nonneg) (fun v => (d v).meas) hc hd hw hempty href ha hdim hb hi
  exact ⟨ε,hε,hε',hbad,he,big_base_estimate ℓ κ d hℓ hbad he⟩

end Manin
