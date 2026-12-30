import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.Support

/-! §4, p. 28. Left translation and a common finite window on the
support of f give the group average without a quotient measure. -/

namespace Manin

open MeasureTheory Set Filter

variable {K E : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableMul K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Γ : Subgroup K} {F : K → E} {f : K → ℝ}

/-- Integrate the sum against the compactly supported bump and change
variables in each term. Both sums reduce to the same finite index set
after weighting. -/
theorem integral_period_window (dg : Measure K) [dg.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts dg] (hf : Continuous f) (hk : HasCompactSupport f)
    (hF : Continuous F) {s : Finset Γ}
    (hs : ∀ k ∈ tsupport f, ∀ γ : Γ, γ ∉ s → F ((γ : K) * k) = 0) :
    Integrable (fun k => f k • (∑' γ : Γ, F ((γ : K) * k))) dg ∧
    Integrable (fun g => (∑' γ : Γ, f ((γ : K)⁻¹ * g)) • F g) dg ∧
    (∫ k, f k • (∑' γ : Γ, F ((γ : K) * k)) ∂dg) =
      ∫ g, (∑' γ : Γ, f ((γ : K)⁻¹ * g)) • F g ∂dg := by
  let p := fun (γ : Γ) (k : K) => f k • F ((γ : K) * k)
  let q := fun (γ : Γ) (g : K) => f ((γ : K)⁻¹ * g) • F g
  have hp (γ : Γ) : Integrable (p γ) dg := by
    have hc : Continuous (p γ) := hf.smul (hF.comp (continuous_const.mul continuous_id))
    exact hc.integrable_of_hasCompactSupport (hk.smul_right (f' := fun k => F ((γ : K) * k)))
  have hq (γ : Γ) : Integrable (q γ) dg := by
    have hc : Continuous (q γ) := (hf.comp (continuous_const.mul continuous_id)).smul hF
    have hck : HasCompactSupport (fun g => f ((γ : K)⁻¹ * g)) :=
      hk.comp_homeomorph (Homeomorph.mulLeft (γ : K)⁻¹)
    exact hc.integrable_of_hasCompactSupport (hck.smul_right (f' := F))
  have he (γ : Γ) : (∫ k, p γ k ∂dg) = ∫ g, q γ g ∂dg := by
    rw [← integral_mul_left_eq_self (μ := dg) (q γ) (γ : K)]
    simp [p, q]
  have hleft : (fun k => f k • (∑' γ : Γ, F ((γ : K) * k))) = fun k => ∑ γ ∈ s, p γ k := by
    funext k
    by_cases hn : f k = 0
    · simp [p, hn]
    rw [tsum_eq_sum (hs k (subset_closure hn)), Finset.smul_sum]
  have hright : (fun g => (∑' γ : Γ, f ((γ : K)⁻¹ * g)) • F g) = fun g => ∑ γ ∈ s, q γ g := by
    funext g
    by_cases hn : F g = 0
    · simp [q, hn]
    have hz : ∀ γ : Γ, γ ∉ s → f ((γ : K)⁻¹ * g) = 0 := by
      intro γ hγ
      refine not_ne_iff.mp fun h => ?_
      apply hn
      simpa only [mul_inv_cancel_left] using hs _ (subset_closure h) γ hγ
    rw [tsum_eq_sum hz, Finset.sum_smul]
  rw [hleft, hright]
  refine ⟨integrable_finset_sum _ (fun γ _ => hp γ),
    integrable_finset_sum _ (fun γ _ => hq γ), ?_⟩
  rw [integral_finset_sum _ (fun γ _ => hp γ), integral_finset_sum _ (fun γ _ => hq γ)]
  exact Finset.sum_congr rfl fun γ _ => he γ

end Manin
