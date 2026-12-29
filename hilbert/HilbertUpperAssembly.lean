import HilbertPlaceMeas
import HilbertUpperCompare
import HilbertUpperUnfold

/-! §25. Deduce all upper integrability, measurability, support and
decay inputs of the WW argument from the actual product test. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation
open scoped Classical ENNReal nonZeroDivisors
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F
local notation "P" => FinitePlace F
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
local notation "ι" => algebraMap F U
attribute [local instance] adelicMeas adelicBorel localMeas localBorel localProper
variable {S : Set (Ideal (𝓞 F))} {K : ℝ}

theorem upper_series_meas (n : V → ℕ) (r : Places S K → ℕ) (E : Finset P)
    (t : LocalTests F) (D : ℂ) (b : Fˣ) (ψ : U → ℂ) (τ : ∀ w : P, fieldAt w → ℂ)
    (hτ : ∀ w, Continuous (τ w))
    (h0 : ∀ w ∉ E, ∀ y ∈ w.maximalIdeal.adicCompletionIntegers F, τ w y = 1)
    (hp : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) * ∏ j, charOne (archCoord j (y.1 j))) :
    Measurable (upperSeries ψ (upperOrbital (eulerTest n r E t) D b) b) := by
  refine (character_meas E ψ τ hτ h0 hp (place_sub (place_comp measurable_snd)
    (place_comp measurable_fst))).mul (tsum_meas _ ?_)
  intro c
  have hl : Measurable (fun z : U × U => ι c + z.1) :=
    (continuous_const.add continuous_id).measurable.comp measurable_fst
  have hr : Measurable (fun z : U × U => ι (b:F) * z.2) :=
    (continuous_const.mul continuous_id).measurable.comp measurable_snd
  exact upper_meas n r E t D b (place_sub (place_comp hl) (place_comp hr))

set_option maxHeartbeats 1200000 in
theorem upper_assembly (μ : Measure U) [μ.IsAddHaarMeasure] (n : V → ℕ)
    (hn : ∀ j, 3 ≤ n j) (r : Places S K → ℕ) (E : Finset P) (t : LocalTests F) (D : ℂ)
    (ψ : U → ℂ) (hψ : Measurable ψ) (unitψ : ∀ z, ‖ψ z‖ = 1) :
    let H := upperIdeal t E * idealIndex r
    let f := upperOrbital (eulerTest n r E t) D
    0 < (Ideal.absNorm H:ℝ) ∧ (∀ b, Integrable (fun z => ψ (-z) * f b z) μ) ∧
    ∃ Cu : ℝ, 0 ≤ Cu ∧ ∀ b, (∫ z, ‖f b z‖ ∂μ) ≠ 0 →
      (∀ j, 0 < coords b j) ∧ (b:F)⁻¹ ∈ (1:J)/(H:J) ∧
      ∃ g : V → ℝ → ℂ, (∀ j, AEStronglyMeasurable (g j) volume) ∧
        (∀ j (x : ℝ), ‖g j x‖ ≤ ((coords b j)⁻¹)^(((n j:ℝ)+1)/2) /
          ‖((1+(coords b j)⁻¹:ℝ):ℂ) + x*Complex.I‖^(n j+1)) ∧
        (∫ z, ‖f b z‖ ∂μ) ≤ Cu * massIntegral volume
          (fun y : V → ℝ => ∏ j, g j (y j)) := by
  intro H f
  have hI : idealIndex r ≠ 0 :=
    prod_ne_zero_iff.mpr fun q _ => pow_ne_zero _ q.property.1
  have hH : H ≠ 0 := mul_ne_zero (upper_ideal_ne t E) hI
  obtain ⟨a,ha,ha'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hH
  obtain ⟨C,_,hf,hp⟩ := upper_projection μ a ha'
  have hm (b : Fˣ) : Measurable (f b) := upper_meas n r E t D b place_id
  have hu (b : Fˣ) (hb : ∀ j, 0 < coords b j) :=
    upper_compare μ n hn r E t D a ha hf hp b hb (hm b).aestronglyMeasurable
  refine ⟨?_,?_,upperBound n E t D * C.toReal,
    mul_nonneg (upper_bound_nonneg _ _ _ _) ENNReal.toReal_nonneg,?_⟩
  · exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hH)
  · intro b
    by_cases hb : ∀ j, 0 < coords b j
    · refine (hu b hb).1.norm.mono'
        ((hψ.comp continuous_neg.measurable).mul (hm b)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => ?_)
      simp [unitψ,f]
    have he (z : U) : f b z = 0 := Classical.byContradiction fun h =>
      hb (upper_euler_support n r E t D b z h).1
    simp [he]
  intro b hb
  obtain ⟨h,hi⟩ := upper_mass_support μ n r E t D b hb
  exact ⟨h,hi,fun j => upperProfile (n j) (coords b j)⁻¹,
    fun j => (upper_profile_continuous _ (inv_pos.mpr (h j))).aestronglyMeasurable,
    fun j x => (upper_profile_abs _ (inv_pos.mpr (h j)) x).le,(hu b h).2⟩

end QuadraticTwists.Hilbert.Hecke
