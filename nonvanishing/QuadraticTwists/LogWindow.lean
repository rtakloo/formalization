import QuadraticTwists.LogUpper
import QuadraticTwists.LogTransfer

/-! # Inner approximation of arbitrary real intervals for the two-sided comparison -/
noncomputable section
namespace QuadraticTwists.Gaussian
open Filter Topology MeasureTheory
open scoped Classical

def inset (I : Set ℝ) (ξ : ℝ) := {x | x-ξ ∈ I ∧ x+ξ ∈ I}

theorem inset_connected {I : Set ℝ} (hi : I.OrdConnected) (ξ : ℝ) :
    (inset I ξ).OrdConnected := by
  constructor
  intro x hx y hy z hz
  exact ⟨hi.out hx.1 hy.1 ⟨sub_le_sub_right hz.1 _,sub_le_sub_right hz.2 _⟩,
    hi.out hx.2 hy.2 ⟨add_le_add_right hz.1 _,add_le_add_right hz.2 _⟩⟩

theorem normal_inset {I : Set ℝ} (hi : I.OrdConnected) (ho : IsOpen I) :
    Tendsto (fun ξ => normalMass (inset I ξ)) (𝓝[>] 0) (𝓝 (normalMass I)) := by
  have hm (ξ) := (inset_connected hi ξ).measurableSet
  have h : Tendsto (fun ξ => ∫ x, (inset I ξ).indicator bell x)
      (𝓝[>] 0) (𝓝 (∫ x, I.indicator bell x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖bell x‖)
      (Eventually.of_forall fun ξ => bell_integrable.aestronglyMeasurable.indicator (hm ξ))
      (Eventually.of_forall fun _ => ae_of_all _ fun x => norm_indicator_le_norm_self bell x)
      bell_integrable.norm ?_
    refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
    by_cases hx : x ∈ I
    · have h₁ : Tendsto (fun ξ => x-ξ) (𝓝[>] (0:ℝ)) (𝓝 x) := by
        simpa using (tendsto_const_nhds (x := x)).sub (tendsto_id.mono_left nhdsWithin_le_nhds :
          Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
      have h₂ : Tendsto (fun ξ => x+ξ) (𝓝[>] (0:ℝ)) (𝓝 x) := by
        simpa using (tendsto_const_nhds (x := x)).add (tendsto_id.mono_left nhdsWithin_le_nhds :
          Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
      filter_upwards [h₁ (ho.mem_nhds hx),h₂ (ho.mem_nhds hx)] with ξ ha hb
      have he : x ∈ inset I ξ := ⟨ha,hb⟩
      simp [Set.indicator,hx,he]
    · filter_upwards [self_mem_nhdsWithin] with ξ hξ
      change 0 < ξ at hξ
      have he : x ∉ inset I ξ := fun h => hx (hi.out h.1 h.2 ⟨by linarith,by linarith⟩)
      simp [Set.indicator,hx,he]
  simp_rw [integral_indicator (hm _),integral_indicator ho.measurableSet] at h
  exact h.div_const _

end QuadraticTwists.Gaussian
