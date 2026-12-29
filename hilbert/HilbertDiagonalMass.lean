import HilbertUnitIntegral
import HilbertWWDivision

/-! §§24–25. The norm of the different equals the absolute discriminant
(K. Conrad, The Different Ideal, Theorem 4.8), used as a relative input.
The exceptional integral in the original b-coordinate uses localHaar,
so the factor is q^d before the q^(−d/2) from line_projection. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "D" => differentIdeal ℤ (𝓞 F)
attribute [local instance] adelicMeas adelicBorel localMeas localBorel localProper hHaar

theorem different_over (E : Finset P) (h : ∀ w ∉ E, localExponent D w = 0) :
    (∏ w ∈ E, w.maximalIdeal.asIdeal ^ localExponent D w) = D := by
  obtain ⟨T,hT,he⟩ := ideal_places (trace_different_nonzero F)
  let f := fun w : P => w.maximalIdeal.asIdeal ^ localExponent D w
  have hl : (∏ w ∈ E, f w) = ∏ w ∈ E ∪ T, f w :=
    prod_subset subset_union_left (fun w _ hw => by simp [f,h w hw])
  have hr : (∏ w ∈ T, f w) = ∏ w ∈ E ∪ T, f w :=
    prod_subset subset_union_right (fun w _ hw => by simp [f,hT w hw])
  exact hl.trans (hr.symm.trans he)

theorem exceptional_norm (E : Finset P) (h : ∀ w ∉ E, localExponent D w = 0)
    (hD : Ideal.absNorm D = (NumberField.discr F).natAbs) :
    (∏ w ∈ E, (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^localExponent D w) = absDiscWW F := by
  have he := congrArg Ideal.absNorm (different_over E h)
  rw [map_prod,hD] at he
  simp only [map_pow] at he
  unfold absDiscWW
  exact_mod_cast he

def exceptionalIdentity (E : Finset P) (t : LocalTests F)
    (τ : ∀ w : P, fieldAt w → ℂ) (B : P → ℂ) : Prop :=
  ∀ w ∈ E, (∫ x, unitFinite t τ w x ∂localHaar w.maximalIdeal) =
    ((((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^localExponent D w) *
      (1-(Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)⁻¹)⁻¹:ℝ):ℂ) * B w

variable [IsTotallyReal F]

theorem exceptional_diagonal_mass (E : Finset P) (h : ∀ w ∉ E, localExponent D w = 0)
    (hD : Ideal.absNorm D = (NumberField.discr F).natAbs) (μ : Measure U)
    (hm : μ (stdBox F) = ∏ w ∈ E, differentScale (localExponent D) w)
    (t : LocalTests F) (τ : ∀ w : P, fieldAt w → ℂ) (B : P → ℂ)
    (hb : exceptionalIdentity E t τ B) :
    ((μ (stdBox F)).toReal:ℂ) * (∏ w ∈ E, ∫ x, unitFinite t τ w x ∂localHaar w.maximalIdeal) =
      (↑(Real.sqrt (absDiscWW F) * zetaWW E):ℂ) * ∏ w ∈ E, B w := by
  have hμ : (μ (stdBox F)).toReal = (Real.sqrt (absDiscWW F))⁻¹ := by
    rw [hm,different_volume,different_over E h,hD,ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hu : 0 < absDiscWW F := zero_lt_one.trans_le (disc_bound F)
  have he : (Real.sqrt (absDiscWW F))⁻¹ * absDiscWW F = Real.sqrt (absDiscWW F) := by
    apply mul_left_cancel₀ (Real.sqrt_pos.mpr hu).ne'
    rw [← mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos.mpr hu).ne',one_mul,← pow_two,Real.sq_sqrt hu.le]
  rw [hμ,prod_congr (s₁:=E) rfl hb,prod_mul_distrib,← Complex.ofReal_prod,prod_mul_distrib,
    exceptional_norm E h hD,← mul_assoc,← Complex.ofReal_mul,← mul_assoc,he]
  rfl

end QuadraticTwists.Hilbert.Hecke
