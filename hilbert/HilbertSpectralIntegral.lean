import HilbertSpectralSums
import Mathlib.MeasureTheory.Integral.Prod

/-! §24. Integrate the finite spectral expansion on the product of
the period domains. In the weighted version the separate factors
need only be integrable after multiplication by their weights. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Finset
open scoped ComplexConjugate
variable {ι U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) (ν : Measure V) [SFinite μ] [SFinite ν]
    (I : Finset ι) (A lam : ι → ℂ) (P : ι → U → ℂ) (Q : ι → V → ℂ)
    (K : U × V → ℂ)

theorem spectralIntegral
    (hp : ∀ i ∈ I, Integrable (P i) μ)
    (hq : ∀ i ∈ I, Integrable (Q i) ν)
    (hk : ∀ᵐ z ∂μ.prod ν, K z = ∑ i ∈ I, A i * lam i * (P i z.1 * conj (Q i z.2))) :
    Integrable K (μ.prod ν) ∧
      (∫ z, K z ∂μ.prod ν) =
        spectralPair I A lam (fun i => ∫ x, P i x ∂μ) (fun i => ∫ y, Q i y ∂ν) := by
  have hi (i : ι) (h : i ∈ I) :
      Integrable (fun z : U × V => A i * lam i * (P i z.1 * conj (Q i z.2))) (μ.prod ν) :=
    ((hp i h).mul_prod (Complex.conjCLE.toContinuousLinearMap.integrable_comp
      (hq i h))).const_mul _
  refine ⟨(integrable_finset_sum I hi).congr (hk.mono fun _ h => h.symm),?_⟩
  rw [integral_congr_ae hk,integral_finset_sum I hi,spectralPair]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,integral_prod_mul (P i) (fun y => conj (Q i y)),integral_conj]

theorem spectralIntegral_weighted (u : U → ℂ) (v : V → ℂ)
    (hp : ∀ i ∈ I, Integrable (fun x => u x * P i x) μ)
    (hq : ∀ i ∈ I, Integrable (fun y => v y * Q i y) ν)
    (hk : ∀ᵐ z ∂μ.prod ν, K z = ∑ i ∈ I, A i * lam i * (P i z.1 * conj (Q i z.2))) :
    Integrable (fun z => u z.1 * conj (v z.2) * K z) (μ.prod ν) ∧
      (∫ z, u z.1 * conj (v z.2) * K z ∂μ.prod ν) =
        spectralPair I A lam (fun i => ∫ x, u x * P i x ∂μ) (fun i => ∫ y, v y * Q i y ∂ν) := by
  refine spectralIntegral μ ν I A lam (fun i x => u x * P i x) (fun i y => v y * Q i y)
    (fun z => u z.1 * conj (v z.2) * K z) hp hq ?_
  filter_upwards [hk] with z hz
  rw [hz,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul]
  ring

end QuadraticTwists.Hilbert.Hecke
