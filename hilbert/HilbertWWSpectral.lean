import HilbertKernelPeriods

/-! §§24–25, (kernel). Contract the spectral expansion in an arbitrary
finite orthonormal basis before integrating. The input is the kernel
expansion for that basis and the action on its vectors. The coefficient
convention is W_i = ∑_j c_ij B_j, so the action uses conjugate entries. -/
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Finset
open scoped ComplexConjugate

theorem spectral_lines {ι J U : Type} [MeasurableSpace U] {ν : Measure U}
    (l : Finset ι) (s : Finset J) (A lam : ι → ℝ)
    (W : ι → U → ℂ) (B R : J → U → ℂ) (c : ι → J → ℂ) (k : U × U → ℂ)
    (expansion : ∀ᵐ z ∂ν.prod ν, k z = ∑ j ∈ s, R j z.1 * conj (B j z.2))
    (action : ∀ j ∈ s, ∀ x, R j x =
      ∑ i ∈ l, (↑(A i * lam i):ℂ) * W i x * conj (c i j))
    (lines : ∀ i ∈ l, ∀ y, W i y = ∑ j ∈ s, c i j * B j y) :
    ∀ᵐ z ∂ν.prod ν, k z =
      ∑ i ∈ l, (↑(A i * lam i):ℂ) * (W i z.1 * conj (W i z.2)) := by
  filter_upwards [expansion] with z hz
  rw [hz]
  trans ∑ j ∈ s, ∑ i ∈ l, (↑(A i * lam i):ℂ) * W i z.1 * conj (c i j) * conj (B j z.2)
  · exact sum_congr rfl fun j hj => by rw [action j hj,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [lines i hi z.2,map_sum,mul_sum,mul_sum]
  exact sum_congr rfl fun j _ => by rw [map_mul]; ring

theorem line_integrability {U : Type} [MeasurableSpace U] {ν : Measure U} [SFinite ν]
    {W : U → ℂ} (h : Integrable W ν) :
    Integrable (fun z : U × U => W z.1 * conj (W z.2)) (ν.prod ν) := by
  have hc : Integrable (fun z => conj (W z)) ν := by
    refine h.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable h.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun z => by simp
  exact h.mul_prod hc

end QuadraticTwists.Hilbert.Hecke
