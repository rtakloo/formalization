import HilbertUpperProjection
import HilbertUpperBudget
import HilbertUpperReal

/-! §25. Real upper-cell profile, with the sign dictated by the matrix
entry −x. At ratio one the substitution x ↦ −x gives realUpper. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation Complex
open scoped Classical
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F
local notation "P" => FinitePlace F

def upperScalar (n : ℕ) : ℂ := (n:ℂ)/(4*Real.pi) * 2^(n+1)

def upperProfile (n : ℕ) (z x : ℝ) : ℂ :=
  (Real.sqrt z:ℂ)^(n+1) / (((1+z:ℝ):ℂ) - x*I)^(n+1)

theorem upper_profile_continuous (n : ℕ) {z : ℝ} (hz : 0 < z) :
    Continuous (upperProfile n z) := by
  unfold upperProfile
  apply Continuous.div continuous_const (by fun_prop)
  intro x
  apply pow_ne_zero
  intro he
  have h := congrArg re he
  simp at h
  linarith

theorem upper_profile_abs (n : ℕ) {z : ℝ} (hz : 0 < z) (x : ℝ) :
    ‖upperProfile n z x‖ = z^(((n:ℝ)+1)/2) / ‖((1+z:ℝ):ℂ) + x*I‖^(n+1) := by
  have hh : ‖((1+z:ℝ):ℂ) - x*I‖ = ‖((1+z:ℝ):ℂ) + x*I‖ := by
    simpa [sub_eq_add_neg] using (Complex.norm_conj (((1+z:ℝ):ℂ) + x*I))
  rw [upperProfile,norm_div,norm_pow,norm_pow,hh,norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hz.le,
    show 1/(2:ℝ)* ↑(n+1) = ((n:ℝ)+1)/2 by push_cast; ring]

theorem upper_profile_eq (n : ℕ) {z : ℝ} (hz : 0 < z) (x : ℝ) :
    realProjector n !![z,-x;0,1] = upperScalar n * upperProfile n z x := by
  have hi : (x:ℂ) + I * ((z:ℂ)+1) = I * (((1+z:ℝ):ℂ) - x*I) := by
    push_cast
    linear_combination (x:ℂ)*Complex.I_sq
  simp only [realProjector,Matrix.of_apply,Matrix.det_fin_two,Matrix.cons_val',Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.empty_val',mul_zero,mul_one,sub_zero,if_pos hz,
    ofReal_neg,neg_neg,ofReal_zero,add_zero,ofReal_one]
  rw [hi,mul_pow,mul_pow,upperScalar,upperProfile]
  rw [← mul_assoc,mul_assoc (_ * 2^(n+1)),mul_left_comm _ (I^(n+1)),
    mul_div_mul_left _ _ (pow_ne_zero _ I_ne_zero),mul_div_assoc]

theorem upper_projectors (n : V → ℕ) (b : Fˣ) (hb : ∀ j, 0 < coords b j) (z : U) :
    (∏ j, realProjector (n j) (matrixReal j (adelicUpper b z))) =
      (∏ j, upperScalar (n j)) * ∏ j, upperProfile (n j) (coords b j)⁻¹ (upperProj z j) := by
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  have he : arch IsTotallyReal.isReal (b:F) j = (coords b j)⁻¹ := by
    unfold coords arch
    rw [map_inv₀,inv_inv]
  rw [upper_real_matrix,he]
  exact upper_profile_eq (n j) (inv_pos.mpr (hb j)) _

variable {S : Set (Ideal (𝓞 F))} {K : ℝ}

def upperBound (n : V → ℕ) (E : Finset P) (t : LocalTests F) (D : ℂ) : ℝ :=
  finiteBudget E t * ‖∏ j, upperScalar (n j)‖ / ‖D‖

omit [IsTotallyReal F] in
theorem upper_bound_nonneg (n : V → ℕ) (E : Finset P) (t : LocalTests F) (D : ℂ) :
    0 ≤ upperBound n E t D :=
  div_nonneg (mul_nonneg (finite_budget_pos E t).le (norm_nonneg _)) (norm_nonneg _)

theorem upper_pointwise (n : V → ℕ) (r : Places S K → ℕ) (E : Finset P)
    (t : LocalTests F) (D : ℂ) (b : Fˣ) (hb : ∀ j, 0 < coords b j) (z : U) :
    ‖upperOrbital (eulerTest n r E t) D b z‖ ≤
      upperBound n E t D * ‖∏ j, upperProfile (n j) (coords b j)⁻¹ (upperProj z j)‖ := by
  rw [upperOrbital,eulerTest,upper_projectors n b hb,upperBound,norm_div,norm_mul,norm_mul,
    div_mul_eq_mul_div,mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (upper_finite_budget r E t b z) (by positivity)) (norm_nonneg _)

end QuadraticTwists.Hilbert.Hecke
