import HilbertRealCoefficient
import HilbertRealTopology

/-! §24. Formal degree orthogonality computes each integrated real
factor. The product uses precisely the measures supplied to the
arithmetic quotient. The test alone has a separate L¹ obligation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Complex
open scoped ComplexConjugate InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
section One
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {μ : Measure RealPGL} {n : ℕ} {ρ : RealPGL → X ≃ₗᵢ[ℂ] X} {v : X}

theorem lowest_square (H : LowestInput μ n ρ v) :
    Integrable (fun g => ‖lowestCoeff ρ v g‖^2) μ ∧
      (∫ g, ‖lowestCoeff ρ v g‖^2 ∂μ) = (realDegree n)⁻¹ := by
  have he := H.orth
  rw [H.unit,one_pow,one_div] at he
  exact ⟨Integrable.of_integral_ne_zero (he.trans_ne (inv_ne_zero (realDegree_pos H.weight).ne')),he⟩

theorem lowest_pair (H : LowestInput μ n ρ v) (g : RealPGL) :
    realTestPGL n H.even g * lowestCoeff ρ v g =
      (realDegree n:ℂ) * (↑(‖lowestCoeff ρ v g‖^2):ℂ) := by
  rw [lowest_projector H,mul_assoc,Complex.conj_mul',ofReal_pow]

theorem lowest_integral (H : LowestInput μ n ρ v) :
    Integrable (fun g => realTestPGL n H.even g * lowestCoeff ρ v g) μ ∧
      (∫ g, realTestPGL n H.even g * lowestCoeff ρ v g ∂μ) = 1 := by
  simp only [lowest_pair H]
  refine ⟨(lowest_square H).1.ofReal.const_mul _,?_⟩
  rw [integral_const_mul,integral_complex_ofReal,(lowest_square H).2,← ofReal_mul,
    mul_inv_cancel₀ (realDegree_pos H.weight).ne',ofReal_one]

end One

theorem lowest_product {V : Type} [Fintype V] {X : V → Type}
    [∀ j, NormedAddCommGroup (X j)] [∀ j, InnerProductSpace ℂ (X j)]
    {ν : V → Measure RealPGL} {n : V → ℕ}
    {ρ : ∀ j, RealPGL → X j ≃ₗᵢ[ℂ] X j} {v : ∀ j, X j}
    (H : ∀ j, LowestInput (ν j) (n j) (ρ j) (v j)) :
    let f := fun g : V → RealPGL => (∏ j, realTestPGL (n j) (H j).even (g j)) *
      ∏ j, lowestCoeff (ρ j) (v j) (g j)
    Integrable f (Measure.pi ν) ∧ (∫ g, f g ∂Measure.pi ν) = 1 := by
  letI : ∀ j, (ν j).IsHaarMeasure := fun j => (H j).haar
  have hs : ∀ j, SigmaFinite (ν j) := fun _ => inferInstance
  let a := fun j g => realTestPGL (n j) (H j).even g * lowestCoeff (ρ j) (v j) g
  have he (j) := lowest_integral (H j)
  simp only [← Finset.prod_mul_distrib]
  refine ⟨@Integrable.fintype_prod_dep ℂ _ V _ (fun _ => RealPGL) a (fun j => ⟨ν j⟩) hs (fun j => (he j).1),?_⟩
  exact (@integral_fintype_prod_eq_prod ℂ _ V _ (fun _ => RealPGL) a (fun j => ⟨ν j⟩) hs).trans (Finset.prod_eq_one fun j _ => (he j).2)

end QuadraticTwists.Hilbert.Hecke
