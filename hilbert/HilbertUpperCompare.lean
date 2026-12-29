import HilbertUpperProfile

/-! §25. Pull the real majorant back to a finite adelic cylinder. Its
measure normalization and the resulting constant do not depend on b. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation
open scoped Classical ENNReal nonZeroDivisors
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F
local notation "P" => FinitePlace F
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
attribute [local instance] adelicMeas adelicBorel

theorem upper_pull (μ : Measure U) (a : 𝓞 F) {C : ℝ≥0∞} (hf : C ≠ ∞)
    (hp : MeasurePreserving upperProj (μ.restrict (upperDomain a)) (C • volume))
    (g : (V → ℝ) → ℂ) (hg : Integrable g) (D : ℝ) :
    let m := (upperDomain a : Set U).indicator (fun z => D * ‖g (upperProj z)‖)
    Integrable m μ ∧ (∫ z, m z ∂μ) = (D * C.toReal) * massIntegral volume g := by
  intro m
  have hi := hg.norm.smul_measure hf
  have hs := (upper_domain_open a).measurableSet
  constructor
  · apply (integrable_indicator_iff hs).mpr
    exact ((hp.integrable_comp hi.aestronglyMeasurable).mpr hi).const_mul D
  unfold m
  have he := integral_map hp.measurable.aemeasurable (f:=fun y => ‖g y‖)
    (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)
  rw [hp.map_eq,integral_smul_measure,smul_eq_mul] at he
  rw [integral_indicator hs,integral_const_mul,← he,← mul_assoc]
  rfl

variable {S : Set (Ideal (𝓞 F))} {K : ℝ}

theorem upper_compare (μ : Measure U) (n : V → ℕ) (hn : ∀ j, 3 ≤ n j)
    (r : Places S K → ℕ) (E : Finset P) (t : LocalTests F) (D : ℂ)
    (a : 𝓞 F) (ha : a ∈ upperIdeal t E * idealIndex r) {C : ℝ≥0∞} (hf : C ≠ ∞)
    (hp : MeasurePreserving upperProj (μ.restrict (upperDomain a)) (C • volume))
    (b : Fˣ) (hb : ∀ j, 0 < coords b j)
    (hm : AEStronglyMeasurable (upperOrbital (eulerTest n r E t) D b) μ) :
    let g := fun y : V → ℝ => ∏ j, upperProfile (n j) (coords b j)⁻¹ (y j)
    let f := upperOrbital (eulerTest n r E t) D b
    Integrable f μ ∧ massIntegral μ f ≤
      (upperBound n E t D * C.toReal) * massIntegral volume g := by
  intro g f
  have hg : Integrable g := (upper_factors _ (fun j => inv_pos.mpr (hb j)) n hn
    (fun j => upperProfile (n j) (coords b j)⁻¹)
    (fun j => (upper_profile_continuous _ (inv_pos.mpr (hb j))).aestronglyMeasurable)
    (fun j x => (upper_profile_abs _ (inv_pos.mpr (hb j)) x).le)).1
  obtain ⟨hi,he⟩ := upper_pull μ a hf hp g hg (upperBound n E t D)
  have hu (z : U) : ‖f z‖ ≤ (upperDomain a : Set U).indicator
      (fun z => upperBound n E t D * ‖g (upperProj z)‖) z := by
    by_cases hz : z ∈ upperDomain a
    · rw [Set.indicator_of_mem hz]
      exact upper_pointwise n r E t D b hb z
    have h0 : f z = 0 := by
      by_contra h; exact hz (upper_clear n r E t D b z h a ha)
    rw [h0,norm_zero,Set.indicator_of_not_mem hz]
  have hi' := hi.mono' hm (Filter.Eventually.of_forall hu)
  exact ⟨hi',(integral_mono hi'.norm hi hu).trans_eq he⟩

end QuadraticTwists.Hilbert.Hecke
