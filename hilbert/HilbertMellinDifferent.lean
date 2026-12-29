import HilbertMellinShell
import HilbertDiagonalMass

/-! §24. Product of the actual exceptional shell integrals.
The norm of the different is the same relative input as in
HilbertDiagonalMass. The second product records the effect of the
WYZ local measure scales separately. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical ENNReal
attribute [local instance] localMeas localBorel localProper hHaar

theorem mellin_cpow_prod {I : Type} (T : Finset I) (f : I → ℝ)
    (hf : ∀ i, 0 ≤ f i) (s : ℂ) :
    (∏ i ∈ T, (f i : ℂ) ^ s) = ((∏ i ∈ T, f i : ℝ) : ℂ) ^ s := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [prod_insert hi,prod_insert hi,ih,Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (hf i) (prod_nonneg fun j _ => hf j)]

variable {F : Type} [Field F] [NumberField F]
variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (σ : ∀ w (hw : w ∈ E), (L w hw).D.Ω)
    (h : ∀ w ∉ E, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    (hD : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (NumberField.discr F).natAbs)

include h hD

theorem mellinDifferent (s : ℂ) :
    (∏ w : E, ∫ y, whittakerAt w.val (L w.val w.property) (σ w.val w.property)
        ((L w.val w.property).h (σ w.val w.property)) y * (‖y‖ : ℂ) ^ s
        ∂(L w.val w.property).P.ν) = (absDiscWW F : ℂ) ^ s := by
  let f := fun w : FinitePlace F =>
    (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ localExponent (differentIdeal ℤ (𝓞 F)) w
  have hf (w : FinitePlace F) : 0 ≤ f w := by unfold f; positivity
  rw [← exceptional_norm E h hD,← mellin_cpow_prod E f hf s,
    ← prod_coe_sort E (fun w => (f w : ℂ) ^ s)]
  exact prod_congr rfl fun w _ => (mellinShell w.val (L w.val w.property)
    (σ w.val w.property) s).2

theorem mellinDifferent_scaled (s : ℂ) :
    (∏ w : E, ∫ y, whittakerAt w.val (L w.val w.property) (σ w.val w.property)
        ((L w.val w.property).h (σ w.val w.property)) y * (‖y‖ : ℂ) ^ s
        ∂(differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w.val • (L w.val w.property).P.ν)) =
      ((Real.sqrt (absDiscWW F))⁻¹ : ℝ) * (absDiscWW F : ℂ) ^ s := by
  simp_rw [integral_smul_measure,Complex.real_smul]
  rw [prod_mul_distrib,mellinDifferent E τ L σ h hD s,← Complex.ofReal_prod,
    ← ENNReal.toReal_prod,prod_coe_sort E (differentScale (localExponent (differentIdeal ℤ (𝓞 F)))),
    different_volume,different_over E h,hD,ENNReal.toReal_ofReal (by positivity)]
  rfl

end QuadraticTwists.Hilbert.Hecke
