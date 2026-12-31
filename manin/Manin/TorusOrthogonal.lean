import Manin.CentralMean
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod

/-! Proposition 8.4. Orthogonality with the given invariant measure on
the norm-one torus. Its full mass occurs on the diagonal. -/

namespace Manin

open MeasureTheory Set
open scoped Classical ComplexConjugate

variable {C L : Type*} [CommGroup C] [TopologicalSpace C] [MeasurableSpace C]
    (dc : Measure C) (χ₀ χ : C →ₜ* Circle)

theorem torus_character_orthogonal [MeasurableMul C] [dc.IsMulLeftInvariant] :
    (∫ c, (χ₀ c : ℂ) * conj (χ c : ℂ) ∂dc) =
      if χ₀ = χ then (dc.real univ : ℂ) else 0 := by
  by_cases h : χ₀ = χ
  · rw [if_pos h, h]
    simp only [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one,
      integral_const, Complex.real_smul, mul_one]
  rw [if_neg h]
  obtain ⟨a, ha⟩ : ∃ a, χ₀ a ≠ χ a := by
    apply not_forall.mp
    intro he
    exact h (ContinuousMonoidHom.ext he)
  have hphase : (χ₀ a : ℂ) * conj (χ a : ℂ) ≠ 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ne_eq, Circle.coe_eq_one, mul_inv_eq_one]
    exact ha
  refine integral_eq_zero_of_central_phase (measurePreserving_mul_left dc a) hphase ?_
  intro c
  simp only [map_mul, Circle.coe_mul]
  exact mul_mul_mul_comm _ _ _ _

variable [MeasurableSpace L] [IsFiniteMeasure dc]

theorem torus_orthogonal_integrable [CompactSpace C] [OpensMeasurableSpace C]
    {dℓ : Measure L} {ψ : L → ℂ} (hψ : Integrable ψ dℓ) :
    Integrable (fun z : C × L => (χ₀ z.1 : ℂ) * ψ z.2 * conj (χ z.1 : ℂ)) (dc.prod dℓ) := by
  have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  have hi : Integrable (fun c => (χ₀ c : ℂ) * conj (χ c : ℂ)) dc :=
    ((hc.comp (map_continuous χ₀)).mul
      (Complex.continuous_conj.comp (hc.comp (map_continuous χ)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  refine (hi.mul_prod hψ).congr (Filter.Eventually.of_forall fun z => ?_)
  exact mul_right_comm _ _ _

variable [MeasurableMul C] [dc.IsMulLeftInvariant]

theorem torus_orthogonal_integral (dℓ : Measure L) [SFinite dℓ] (ψ : L → ℂ) :
    (∫ z : C × L, (χ₀ z.1 : ℂ) * ψ z.2 * conj (χ z.1 : ℂ) ∂dc.prod dℓ) =
      if χ₀ = χ then (dc.real univ : ℂ) * (∫ l, ψ l ∂dℓ) else 0 := by
  have he (z : C × L) : (χ₀ z.1 : ℂ) * ψ z.2 * conj (χ z.1 : ℂ) =
      (χ₀ z.1 : ℂ) * conj (χ z.1 : ℂ) * ψ z.2 := mul_right_comm _ _ _
  simp_rw [he]
  rw [integral_prod_mul (fun c => (χ₀ c : ℂ) * conj (χ c : ℂ)) ψ,
    torus_character_orthogonal dc χ₀ χ]
  split <;> simp

theorem torus_orthogonal [CompactSpace C] [OpensMeasurableSpace C]
    {dℓ : Measure L} [SFinite dℓ] {ψ : L → ℂ} (hψ : Integrable ψ dℓ) :
    Integrable (fun z : C × L => (χ₀ z.1 : ℂ) * ψ z.2 * conj (χ z.1 : ℂ)) (dc.prod dℓ) ∧
    (∫ z : C × L, (χ₀ z.1 : ℂ) * ψ z.2 * conj (χ z.1 : ℂ) ∂dc.prod dℓ) =
      if χ₀ = χ then (dc.real univ : ℂ) * (∫ l, ψ l ∂dℓ) else 0 :=
  ⟨torus_orthogonal_integrable dc χ₀ χ hψ, torus_orthogonal_integral dc χ₀ χ dℓ ψ⟩

end Manin
