import HilbertGlobalUnfold
import Mathlib.MeasureTheory.Integral.Prod

/-! §24, (kernel), (coeff), (divisions). The two test factors are
included in the functions P and W. Take g=e and L=1 for WW. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Finset
open scoped ComplexConjugate
variable {ι U V : Type} [MeasurableSpace U] [MeasurableSpace V]

def mass (Z : ℝ) (ρ : ℂ) := ‖ρ‖ ^ 2 / Z

theorem kernel_periods (μ : Measure U) (ν : Measure V) [SFinite μ] [SFinite ν]
    (s : Finset ι) (A lam L : ι → ℝ) (ρ : ι → ℂ) (P : ι → U → ℂ) (W : ι → V → ℂ)
    (k : U × V → ℂ) {Z g e : ℝ} (hz : Z ≠ 0) (hg : g ≠ 0) (he : e ≠ 0)
    (hp : ∀ i ∈ s, (∫ x, P i x ∂μ) = ρ i * g * L i)
    (hw : ∀ i ∈ s, (∫ y, W i y ∂ν) = ρ i * e)
    (hi : ∀ i ∈ s, Integrable (fun z : U × V => P i z.1 * conj (W i z.2)) (μ.prod ν))
    (hk : ∀ᵐ z ∂μ.prod ν, k z =
      ∑ i ∈ s, (↑(A i * lam i):ℂ) * (P i z.1 * conj (W i z.2))) :
    (∫ z, k z ∂μ.prod ν) / (↑(Z*g*e):ℂ) =
      ↑(∑ i ∈ s, mass Z (ρ i) * A i * (lam i * L i)) := by
  rw [integral_congr_ae hk,integral_finset_sum s (fun i h => (hi i h).const_mul _),
    sum_div,Complex.ofReal_sum]
  refine sum_congr rfl fun i h => ?_
  rw [integral_const_mul,integral_prod_mul (P i) (fun y => conj (W i y)),
    integral_conj,hp i h,hw i h,map_mul,Complex.conj_ofReal]
  unfold mass
  push_cast
  rw [← Complex.mul_conj']
  field_simp [Complex.ofReal_ne_zero.mpr hz,Complex.ofReal_ne_zero.mpr he,Complex.ofReal_ne_zero.mpr hg]
  ring

end QuadraticTwists.Hilbert.Hecke
