import Manin.TorusCutoff
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! Proposition 8.4. The limiting functional for tests supported
in a fixed cylinder is a finite sum of continuous Fourier coefficients. -/

namespace Manin
open Filter MeasureTheory Set
open scoped ComplexConjugate

variable {H L : Type*} [Group H] [TopologicalSpace H] [CompactSpace H]
    [TopologicalSpace L] [MeasurableSpace H] [MeasurableSpace L]
    [OpensMeasurableSpace (H × L)]
    (dc : Measure H) [IsFiniteMeasure dc] (dℓ : Measure L) [IsFiniteMeasureOnCompacts dℓ]
    (b : L → ℝ) (hb : Continuous b) (hk : HasCompactSupport b)

include hb hk

theorem exists_torus_single_coefficient (σ : H →ₜ* Circle) :
    ∃ P : C(H × ↥(tsupport b), ℂ) →L[ℂ] ℂ, ∀ f,
      P f = ∫ z : H × L, torusCutoff b f z * conj (σ z.1 : ℂ) ∂dc.prod dℓ := by
  letI : CompactSpace ↥(tsupport b) := isCompact_iff_compactSpace.mp hk
  let μ := dc.prod dℓ
  let w : H × L → ℂ := fun z => conj (σ z.1 : ℂ)
  have hw : Continuous w := Complex.continuous_conj.comp
    (continuous_subtype_val.comp ((map_continuous σ).comp continuous_fst))
  have hg : Integrable (fun z : H × L => ‖b z.2‖) μ := by
    apply (hb.comp continuous_snd).norm.integrable_of_hasCompactSupport
    refine HasCompactSupport.intro'
      ((isCompact_univ (X := H)).prod (show IsCompact (tsupport b) from hk))
      (isClosed_univ.prod (isClosed_tsupport b)) ?_
    intro z hz
    have h : b z.2 = 0 := by
      by_contra hn
      exact hz ⟨mem_univ _, subset_closure hn⟩
    simp [h]
  have hbound (f : C(H × ↥(tsupport b), ℂ)) (z : H × L) :
      ‖torusCutoff b f z * w z‖ ≤ ‖b z.2‖ * ‖f‖ := by
    rw [norm_mul, show ‖w z‖ = 1 from (Complex.norm_conj (σ z.1 : ℂ)).trans (Circle.norm_coe (σ z.1)),
      mul_one, mul_comm]
    exact torusCutoff_norm_le b f z
  have hi (f : C(H × ↥(tsupport b), ℂ)) :
      Integrable (fun z => torusCutoff b f z * w z) μ :=
    (hg.mul_const ‖f‖).mono' ((torusCutoff_continuous b f hb).mul hw).aestronglyMeasurable
      (Eventually.of_forall (hbound f))
  let P : C(H × ↥(tsupport b), ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ z, torusCutoff b f z * w z ∂μ
      map_add' := by
        intro f g
        simp only [torusCutoff_add, add_mul]
        exact integral_add (hi f) (hi g)
      map_smul' := by
        intro a f
        change (∫ z, torusCutoff b (a • f) z * w z ∂μ) =
          a * (∫ z, torusCutoff b f z * w z ∂μ)
        simp only [torusCutoff_smul, smul_eq_mul, mul_assoc, integral_const_mul] }
  have hp (f : C(H × ↥(tsupport b), ℂ)) :
      ‖P f‖ ≤ (∫ z : H × L, ‖b z.2‖ ∂μ) * ‖f‖ := by
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le (hg.mul_const ‖f‖) (Eventually.of_forall (hbound f))
  exact ⟨P.mkContinuous _ hp, fun _ => rfl⟩

theorem exists_torus_coefficient {E : Type*} [Fintype E]
    (σ : E → H →ₜ* Circle) (A : E → ℂ) (B : ℂ) (sT : ℕ) :
    ∃ P : C(H × ↥(tsupport b), ℂ) →L[ℂ] ℂ, ∀ f,
      P f = (sT : ℂ) * (∑ i, (∫ z : H × L, torusCutoff b f z *
        conj (σ i z.1 : ℂ) ∂dc.prod dℓ) * A i) * B := by
  choose Q hQ using fun i => exists_torus_single_coefficient dc dℓ b hb hk (σ i)
  refine ⟨B • ((sT : ℂ) • (∑ i, A i • Q i)), fun f => ?_⟩
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul, hQ]
  rw [mul_comm B]
  refine congrArg (fun x : ℂ => (sT : ℂ) * x * B) ?_
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end Manin
