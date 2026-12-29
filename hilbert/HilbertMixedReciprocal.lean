import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Basic

/-! §25. Inversion on the real torus preserves dz/|z|. The point zero
is removed before applying the Jacobian theorem. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Set

theorem mixed_reciprocal_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    (Integrable (fun z : ℝ => |z|⁻¹ • f z⁻¹) ↔ Integrable (fun z : ℝ => |z|⁻¹ • f z)) ∧
    (∫ z : ℝ, |z|⁻¹ • f z⁻¹) = ∫ z : ℝ, |z|⁻¹ • f z := by
  let S : Set ℝ := {0}ᶜ
  have hs : MeasurableSet S := (measurableSet_singleton _).compl
  have hd : ∀ x ∈ S, HasDerivWithinAt (fun z : ℝ => z⁻¹) (-(x ^ 2)⁻¹) S x :=
    fun _ hx => hasDerivWithinAt_inv hx S
  have hi : InjOn (fun z : ℝ => z⁻¹) S := fun _ _ _ _ h => inv_injective h
  have he : (fun z : ℝ => z⁻¹) '' S = S := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact inv_ne_zero hx
    exact fun hz => ⟨z⁻¹,inv_ne_zero hz,inv_inv z⟩
  let g := fun z : ℝ => |z|⁻¹ • f z
  have hf (z : ℝ) : |-(z ^ 2)⁻¹| • g z⁻¹ = |z|⁻¹ • f z⁻¹ := by
    unfold g
    rw [smul_smul,abs_neg,abs_inv,abs_pow,abs_inv,inv_inv]
    by_cases hz : z = 0
    · simp [hz]
    rw [← inv_pow,pow_two,mul_assoc,inv_mul_cancel₀ (abs_ne_zero.mpr hz),mul_one]
  have hm : (volume : Measure ℝ).restrict S = volume := by simp [S]
  have h1 := integrableOn_image_iff_integrableOn_abs_deriv_smul hs hd hi g
  have h2 := integral_image_eq_integral_abs_deriv_smul hs hd hi g
  simp only [he,hf,IntegrableOn,hm] at h1 h2
  exact ⟨h1.symm,h2.symm⟩

theorem mixed_reciprocal (f : ℝ → ℂ) :
    (∫ z : ℝ, f z⁻¹ / (↑|z|:ℂ)) = ∫ z : ℝ, f z / (↑|z|:ℂ) := by
  simpa only [Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm] using
    (mixed_reciprocal_smul f).2

theorem mixed_reciprocal_integrable (f : ℝ → ℝ) :
    Integrable (fun z : ℝ => f z⁻¹ / |z|) ↔ Integrable (fun z : ℝ => f z / |z|) := by
  simpa only [smul_eq_mul,div_eq_mul_inv,mul_comm] using (mixed_reciprocal_smul f).1

end QuadraticTwists.Hilbert.Hecke
