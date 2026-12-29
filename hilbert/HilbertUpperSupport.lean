import HilbertUpperLocal

/-! §25. Uniform inverse support and total positivity of the upper ratio,
both at pointwise nonzero values and at nonzero integrated mass. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
variable {S : Set (Ideal (𝓞 F))} {K : ℝ}

theorem upper_finite_support (r : Places S K → ℕ) (E : Finset P) (t : LocalTests F)
    (b : Fˣ) (z : U) :
    (Function.mulSupport fun w => finiteTest r E t w (matrixFinite w (adelicUpper b z))).Finite := by
  have he : adelicUpper b z = shiftMatrix (z,0) (upperRep b 0) := by
    rw [shift_upper]
    simp
  rw [he]
  exact shifted_support r E t (z,0) (bruhatRep (.inl (b,0)))

variable [IsTotallyReal F]

theorem upper_real_matrix (j : V) (b : Fˣ) (z : U) :
    matrixReal j (adelicUpper b z) =
      !![arch IsTotallyReal.isReal (b:F) j,-archCoord j (z.1 j);0,1] := by
  ext i k
  fin_cases i <;> fin_cases k
  · exact InfinitePlace.Completion.extensionEmbedding_of_isReal_coe (IsTotallyReal.isReal j) (b:F)
  · exact map_neg (archCoord j) _
  · exact map_zero (archCoord j)
  · exact map_one (archCoord j)

theorem upper_euler_support (n : V → ℕ) (r : Places S K → ℕ) (E : Finset P)
    (t : LocalTests F) (D : ℂ) (b : Fˣ) (z : U)
    (h : upperOrbital (eulerTest n r E t) D b z ≠ 0) :
    (∀ j, 0 < coords b j) ∧
    (b:F)⁻¹ ∈ (1:J)/((upperIdeal t E * idealIndex r : Ideal (𝓞 F)):J) ∧
    (∀ w : P, ∃ i : ℕ, upperIdeal t E * idealIndex r ≤ w.maximalIdeal.asIdeal ^ i ∧
      (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^(-(i:ℝ)) ≤ w (b:F) ∧
      ‖z.2 w.maximalIdeal‖ ≤ (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^i) := by
  have htest : eulerTest n r E t (adelicUpper b z) ≠ 0 :=
    fun he => h (by rw [upperOrbital,he,zero_div])
  unfold eulerTest at htest
  have hw (w : P) := upper_local_support r E t w b (z.2 w.maximalIdeal) (by
    rw [← upper_finite_matrix]
    intro he
    exact left_ne_zero_of_mul htest (finprod_eq_zero _ w he (upper_finite_support r E t b z)))
  refine ⟨?_,?_,hw⟩
  · intro j
    have hp : 0 < (matrixReal j (adelicUpper b z)).det := by
      by_contra hz
      exact right_ne_zero_of_mul htest (prod_eq_zero (mem_univ j) (by rw [realProjector,if_neg hz]))
    rw [upper_real_matrix] at hp
    simp [Matrix.det_fin_two] at hp
    unfold coords arch
    rw [map_inv₀]
    exact inv_pos.mpr hp
  have hi : idealIndex r ≠ 0 :=
    prod_ne_zero_iff.mpr fun q _ => pow_ne_zero _ q.property.1
  apply inverse_local _ (mul_ne_zero (upper_ideal_ne t E) hi) b
  intro v
  obtain ⟨i,hi',hb,_⟩ := hw (FinitePlace.mk v)
  rw [FinitePlace.maximalIdeal_mk] at hi' hb
  exact ⟨i,hi',hb⟩

attribute [local instance] adelicMeas

theorem upper_mass_support (μ : Measure U) (n : V → ℕ) (r : Places S K → ℕ)
    (E : Finset P) (t : LocalTests F) (D : ℂ) (b : Fˣ)
    (h : (∫ z, ‖upperOrbital (eulerTest n r E t) D b z‖ ∂μ) ≠ 0) :
    (∀ j, 0 < coords b j) ∧
    (b:F)⁻¹ ∈ (1:J)/((upperIdeal t E * idealIndex r : Ideal (𝓞 F)):J) := by
  obtain ⟨z,hz⟩ : ∃ z, upperOrbital (eulerTest n r E t) D b z ≠ 0 := by
    by_contra! he
    exact h (by simp [he])
  have hs := upper_euler_support n r E t D b z hz
  exact ⟨hs.1,hs.2.1⟩

end QuadraticTwists.Hilbert.Hecke
