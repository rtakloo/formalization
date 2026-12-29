import HilbertUnitFactors

/-! §25. Exact identity of the global diagonal at the unit ideal. -/
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F
local notation "P" => FinitePlace F
variable {S : Set (Ideal (𝓞 F))} {K : ℝ}

variable [IsTotallyReal F]
attribute [local instance] adelicMeas adelicBorel localMeas localBorel localProper hHaar

theorem unit_infinite (n : V → ℕ) (z : U) :
    (∏ j, charOne (archCoord j ((-z).1 j))) *
    (∏ j, realProjector (n j) (matrixReal j (adelicUpper 1 z))) =
      ∏ j, unitReal (n j) (upperProj z j) := by
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  rw [upper_real_matrix,unitReal]
  change charOne (archCoord j (-(z.1 j))) * realProjector (n j)
    !![arch IsTotallyReal.isReal ((1:Fˣ):F) j,-upperProj z j;0,1] = _
  rw [map_neg,show arch IsTotallyReal.isReal ((1:Fˣ):F) j = 1 by simp [arch],
    upper_profile_eq _ one_pos]
  rfl

theorem unit_packet (n : V → ℕ) (E : Finset P) (t : LocalTests F)
    (ψ : U → ℂ) (τ : ∀ w : P, fieldAt w → ℂ)
    (h0 : ∀ w ∉ E, ∀ y ∈ w.maximalIdeal.adicCompletionIntegers F, τ w y = 1)
    (hp : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) * ∏ j, charOne (archCoord j (y.1 j)))
    (z : U) :
    ψ (-z) * eulerTest n (0 : Places S K → ℕ) E t (adelicUpper 1 z) =
      (cylinder E : Set U).indicator (fun y => linePacket E (unitFinite t τ)
        (fun j => unitReal (n j)) (lineProj E y)) z := by
  rw [hp,eulerTest,mul_mul_mul_comm,unit_infinite n z,unit_finite E t τ h0 z]
  by_cases hz : z ∈ cylinder E
  · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz]
    rfl
  rw [Set.indicator_of_not_mem hz,Set.indicator_of_not_mem hz,zero_mul]

theorem unit_integral (μ : Measure U) [μ.IsAddHaarMeasure] (n : V → ℕ) (E : Finset P)
    (t : LocalTests F) (D : ℂ) (ψ : U → ℂ) (τ : ∀ w : P, fieldAt w → ℂ)
    (hτ : ∀ w, Continuous (τ w))
    (h0 : ∀ w ∉ E, ∀ y ∈ w.maximalIdeal.adicCompletionIntegers F, τ w y = 1)
    (hp : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) * ∏ j, charOne (archCoord j (y.1 j))) :
    (∫ z, ψ (-z) * upperOrbital (eulerTest n (0 : Places S K → ℕ) E t) D 1 z ∂μ) =
      ((μ (stdBox F)).toReal:ℂ) * ((∏ w ∈ E, ∫ x, unitFinite t τ w x ∂localHaar w.maximalIdeal) *
        ∏ j, realUpper (n j)) / D := by
  have hm (w : P) (_ : w ∈ E) : Measurable (unitFinite t τ w) :=
    (((hτ w).comp continuous_neg).mul (exceptional_line_cont t w)).measurable
  simp only [upperOrbital,← mul_div_assoc,unit_packet n E t ψ τ h0 hp]
  rw [integral_div,line_integral E μ _ _ hm (fun j => unit_real_meas (n j))]
  simp only [unit_real]

end QuadraticTwists.Hilbert.Hecke
