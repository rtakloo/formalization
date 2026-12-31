import Manin.BoxTail
import Mathlib.Topology.UrysohnsLemma

/-! Corollary 8.5. For the trivial unipotent group, the absolute integral
bound of Proposition 8.4 bounds every finite inverse-height sum in a ball. -/

namespace Manin

open MeasureTheory

variable {Γ A V : Type*} [MeasurableSpace A] [TopologicalSpace A]
    [MeasurableSpace V] [NormedAddCommGroup V] [ProperSpace V]

theorem boxMass_of_toric_upper {D : CountingData Γ A V}
    (hu : ∀ (φ : A → ℂ) (ψ : V → ℂ), Continuous φ → Continuous ψ → HasCompactSupport ψ →
      ∃ C : ℝ, ∀ t : V,
        Summable (fun γ => ∫ _ : Unit,
          ‖(((D.height γ)⁻¹ : ℝ) : ℂ) * (φ (D.adelic γ) * ψ (D.multiheight γ - t))‖
            ∂Measure.dirac ()) ∧
        (∑' γ, ∫ _ : Unit,
          ‖(((D.height γ)⁻¹ : ℝ) : ℂ) * (φ (D.adelic γ) * ψ (D.multiheight γ - t))‖
            ∂Measure.dirac ()) ≤ C) :
    ∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r) := by
  intro r
  obtain ⟨b, hb, _, hk, _⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_closedBall (0 : V) r) isClosed_empty (Set.disjoint_empty _)
  let ψ : V → ℂ := fun v => (b v : ℂ)
  have hψ : Continuous ψ := Complex.continuous_ofReal.comp b.continuous
  have hψk : HasCompactSupport ψ :=
    hk.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero
  obtain ⟨C, hC⟩ := hu (fun _ => 1) ψ continuous_const hψ hψk
  refine ⟨max C 0, le_max_right _ _, fun t s hs => ?_⟩
  obtain ⟨hsum, hbound⟩ := hC t
  simp only [integral_dirac, one_mul] at hsum hbound
  refine le_trans ?_ (hbound.trans (le_max_left _ _))
  refine le_trans ?_ (hsum.sum_le_tsum s fun _ _ => norm_nonneg _)
  refine Finset.sum_le_sum fun γ hγ => ?_
  have hmem : D.multiheight γ - t ∈ Metric.closedBall (0 : V) r := by
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hs γ hγ
  have hone : ψ (D.multiheight γ - t) = 1 := by
    change (b (D.multiheight γ - t) : ℂ) = 1
    rw [show b (D.multiheight γ - t) = 1 from hb hmem, Complex.ofReal_one]
  simp only [hone, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (D.height_pos γ).le), le_refl]

end Manin
