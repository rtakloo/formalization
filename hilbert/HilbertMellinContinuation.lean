import HilbertMellinGamma
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness

/-! §24. Extend the unfolded identity inside a half-plane free of
gamma poles and evaluate at zero. No convergence of the Euler
product at the central point is used. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Filter
open scoped Topology
variable {V : Type} [Fintype V] (l : V → ℕ) (hl : ∀ v, 0 < l v)
    (D : ℝ) (hD : 0 < D) (ρ : ℂ) (P Lfin : ℂ → ℂ)
    (hp : Differentiable ℂ P) (hf : Differentiable ℂ Lfin) (B : ℝ)
    (right : ∀ s : ℂ, B < s.re →
      P s = ρ * ((D : ℂ) ^ s * mellinGamma l s * Lfin (s + 1/2)))
include hl hD hp hf right

theorem mellin_continuation (s : ℂ) (hs : -1 < s.re) :
    P s = ρ * ((D : ℂ) ^ s * mellinGamma l s * Lfin (s + 1/2)) := by
  let U := {t : ℂ | -1 < t.re}
  let Q := fun t : ℂ => ρ * ((D : ℂ) ^ t * mellinGamma l t * Lfin (t + 1/2))
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hq : DifferentiableOn ℂ Q U := by
    intro t ht
    have hc : DifferentiableAt ℂ (fun z : ℂ => (D : ℂ) ^ z) t :=
      differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hD.ne'))
    have ha : DifferentiableAt ℂ (fun z : ℂ => z + 1/2) t := by fun_prop
    exact (((hc.mul (mellinGamma_regular l hl t ht)).mul
      ((hf _).comp t ha)).const_mul ρ).differentiableWithinAt
  obtain ⟨r,hr⟩ := exists_gt (max B (-1))
  have hrU : (r : ℂ) ∈ U := (max_lt_iff.mp hr).2
  have hrB : B < (r : ℂ).re := (max_lt_iff.mp hr).1
  have he : P =ᶠ[𝓝 (r : ℂ)] Q := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hrB] with z hz
    exact right z hz
  exact (hp.differentiableOn.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (hq.analyticOnNhd ho) (convex_halfSpace_re_gt (-1)).isPreconnected hrU he hs

theorem mellin_central :
    P 0 = ρ * ((∏ v, Real.Gamma (l v) / (2 * Real.pi) ^ l v : ℝ) : ℂ) * Lfin (1/2) := by
  rw [mellin_continuation l hl D hD ρ P Lfin hp hf B right 0 (by simp),
    Complex.cpow_zero,one_mul,mellinGamma_zero,zero_add,mul_assoc]

end QuadraticTwists.Hilbert.Hecke
