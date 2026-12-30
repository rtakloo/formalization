import Manin.FourierDensity
import Manin.FourierSpan
import Manin.FourierKernel

/-! Proposition 6.1. The value of a continuous orbit at the identity
belongs to the closed span of its unitary character projections. -/

namespace Manin
open MeasureTheory Filter Topology

variable {H X : Type*} [Group H] [TopologicalSpace H] [CompactSpace H] [T2Space H]
    [MeasurableSpace H] [OpensMeasurableSpace H] [TopologicalSpace X] [CompactSpace X]
    (σ : Measure H) [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    {Φ : H → C(X,ℂ)} {M : Submodule ℂ C(X,ℂ)}

theorem orbit_mem_fourier_closure (hΦ : Continuous Φ)
    (hsep : ∀ g h : H, g ≠ h → ∃ f ∈ phaseCharacters H, f g ≠ f h)
    (hM : ∀ f ∈ phaseCharacters H, (∫ h, f h • Φ h ∂σ) ∈ M) :
    Φ 1 ∈ closure (M : Set C(X,ℂ)) := by
  rw [← closure_closure]
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨k,_,_,_,hk⟩ := exists_fourier_kernel σ hΦ Filter.univ_mem hε
  let w : C(H,ℂ) := ⟨fun h => (k h : ℂ), Complex.continuous_ofReal.comp k.continuous⟩
  have ht := fourierIntegral_of_dense_span σ hΦ (dense_trig H hsep).closure_eq hM w
  refine ⟨_,ht,?_⟩
  rw [dist_comm, dist_eq_norm]
  simpa only [w, ContinuousMap.coe_mk, Complex.coe_smul] using hk

end Manin
