import Manin.GroupAverage
import Manin.SmallBumps
import Manin.ComplexGroup

/-! Corollary 6.4. Use the volume bound for a general linear pairing κ,
including coordinatewise ordered real tuples. -/
namespace Manin
open MeasureTheory Filter Set

variable {G A W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W]
    {Γ : Subgroup G} {D : CountingData Γ A W} {κ : W →L[ℝ] ℝ} {u : G → W} {ξ : G → A}
    (H : GroupHeight D κ u ξ) {dg ν : Measure G}
    (hν : ν = dg.withDensity (fun g => ENNReal.ofReal (Real.exp (-κ (u g)))))

include H hν

omit [IsTopologicalGroup G] [CompactSpace A] in
theorem nil_groupWeight_integral (F : G → ℂ) (φ : A → ℂ) (ψ : W → ℂ) (t : W) :
    (∫ g, F g * (φ (ξ g) * ψ (u g - t)) ∂ν) =
    ∫ g, F g * groupWeight κ u ξ φ ψ t g ∂dg := by
  have hc : Continuous (fun g => Real.exp (-κ (u g))) := Real.continuous_exp.comp (κ.continuous.comp (continuous_groupHeight H)).neg
  rw [hν, integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [Function.comp_apply, Pi.neg_apply, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Complex.real_smul, groupWeight]
  ring

theorem nil_box_of_volume [ProperSpace W] [BorelSpace W] [T2Space G]
    [MeasurableMul G] [DiscreteTopology Γ] [dg.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts dg] [dg.IsOpenPosMeasure]
    (hΓ : IsClosed (Γ : Set G)) (hb : VolumeBoxBound ν u) :
    ∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r) := by
  obtain ⟨f,hf,hk,hn,_,hnorm⟩ := exists_normalized_bump dg (1 : G) univ_mem
  letI := isProbabilityMeasure_bumpMeasure hf hn hnorm
  have hμ := ae_mem_tsupport_bumpMeasure (dg := dg) hf
  have hm := smoothedBound_of_groupHeight H dg hf hn hk hν hΓ hb
  obtain ⟨R,hR⟩ := motion_of_ratios (D := D) H.ratios (groupHeight_one H) hk hμ
  intro r
  refine boxMass_of_smoothedBound (r := r) (R := R) (L := ‖κ‖ * R) ?_ ?_ hm
  · intro t v hv
    rwa [Metric.mem_closedBall, dist_eq_norm] at hv
  · filter_upwards [hR] with k hk' x
    refine ⟨hk' x, ?_⟩
    rw [← H.pairing x, add_comm, ← sub_le_iff_le_add, ← map_sub]
    exact (le_abs_self _).trans ((κ.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hk' x) (norm_nonneg _)))

end Manin
