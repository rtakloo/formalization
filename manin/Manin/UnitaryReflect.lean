import Manin.UnitaryTate
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Reflection of both argument and value preserves complex differentiability.
The two conjugations act together on the slope quotient. -/

namespace Manin

open Filter Topology
open scoped ComplexConjugate

theorem unitary_reflect_diff {f : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ f (conj z)) :
    DifferentiableAt ℂ (fun s => conj (f (conj s))) z := by
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝[≠] z) (𝓝[≠] (conj z)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(Complex.continuous_conj.tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    change conj w ≠ conj z
    intro he
    apply (show w ≠ z from hw)
    simpa only [Complex.conj_conj] using congrArg (conj : ℂ → ℂ) he
  refine HasDerivAt.differentiableAt (f' := conj (deriv f (conj z))) ?_
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hs := (hasDerivAt_iff_tendsto_slope.mp h.hasDerivAt).comp hc
  refine ((Complex.continuous_conj.tendsto _).comp hs).congr' (Eventually.of_forall ?_)
  intro w
  simp only [Function.comp_apply, slope_def_field, map_div₀, map_sub, Complex.conj_conj]

end Manin
