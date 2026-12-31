import Manin.NilAngularVariation
import Manin.NilWeighted
import Manin.NilExp
import Manin.SectionFour

/-! Section 6. Smoothed counting at the identity for arbitrary continuous
angular tests, using compact control of all contributing directions. -/

namespace Manin

open MeasureTheory Set Filter Topology

variable {P A V : Type*} [MeasurableSpace A] [TopologicalSpace A]
    [MeasurableSpace V] [NormedAddCommGroup V] [NormedSpace ℝ V] [LocallyCompactSpace V]
    {D : CountingData P A V} {φ : A → ℂ} {ψ : V → ℂ} {W : ℝ → ℂ} {R : ℝ}

/-- A single angular cutoff preserves all terms of the enlarged windows
eventually, and it preserves the limiting slice integral exactly. -/
theorem nil_smooth_fixed (hv : VagueProducts D) (hk : CompactControl D)
    (hφ : Continuous φ) (hψ : Continuous ψ) (hW : ContinuousOn W (Ioi 0))
    (hc : HasCompactSupport (fun x : Ioi (0 : ℝ) => W x))
    (hR : 0 < R) (hcut : ∀ z > R, W (Real.exp z) = 0) :
    Tendsto (nilSmooth D φ ψ W R) atTop (𝓝 ((∫ x in Ioi 0, W x) * testConstant D φ ψ)) := by
  obtain ⟨L, hL, hwin⟩ := nil_angular_compact (windowSupport_of_compactControl hk) hR
  obtain ⟨K, hK, hσ, _⟩ := hk
  obtain ⟨g, hg, _, hgc, _⟩ :=
    exists_continuous_one_zero_of_isCompact (hK.union hL) isClosed_empty (Set.disjoint_empty _)
  let χ : V → ℂ := fun v => g v • ψ v
  have hχ : Continuous χ := g.continuous.smul hψ
  have hcχ : HasCompactSupport χ := hgc.smul_right (f' := ψ)
  have heq (v : V) (hv : v ∈ K ∪ L) : χ v = ψ v := by
    have hg1 : g v = 1 := hg hv
    simp [χ, hg1]
  have hconst : testConstant D φ χ = testConstant D φ ψ := by
    have hi : (∫ v, χ v ∂D.sigma) = ∫ v, ψ v ∂D.sigma :=
      integral_congr_ae (hσ.mono fun v h => heq v (Or.inl h))
    rw [testConstant, testConstant, hi]
  have ht := tendsto_nilSmooth hv hφ hχ hcχ (continuous_nil_exp_weight hW)
    (compact_nil_exp_weight hc) hcut
  rw [integral_nil_exp_weight, hconst] at ht
  refine ht.congr' ?_
  filter_upwards [hwin] with B hB
  unfold nilSmooth
  refine congrArg (fun a : ℂ => a / (scale D.b B : ℂ)) (Finset.sum_congr rfl ?_)
  intro x hx
  rw [mul_comm B] at hx
  rw [heq _ (Or.inr (hB x hx))]

end Manin
