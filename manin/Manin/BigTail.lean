import Manin.BigScale
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith

/-! Theorem 10.1. Pass from tightness relative to full volume to
the normalization at B, even after enlarging the ball by a fixed factor. -/
namespace Manin
open MeasureTheory Filter Topology

variable {G Z : Type*} [MeasurableSpace G] [TopologicalSpace Z] (μ : Measure G)
    (π : G → Z) (V : ℝ → Set G) {a c L : ℝ} {b : ℕ}

def BigProjectedTight : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : Set Z, IsCompact C ∧
    ∀ᶠ B : ℝ in atTop, μ.real (V B ∩ π ⁻¹' Cᶜ) ≤ ε * μ.real (V B)

theorem big_tail_scale (hc : 0 < c) (hL : 0 < L)
    (hV : Tendsto (fun B => μ.real (V B) / bigScale a b B) atTop (𝓝 L))
    (ht : BigProjectedTight μ π V) :
    ∀ δ : ℝ, 0 < δ → ∃ C : Set Z, IsCompact C ∧
      ∀ᶠ B : ℝ in atTop, μ.real (V (c*B) ∩ π ⁻¹' Cᶜ) / bigScale a b B ≤ δ := by
  intro δ hδ
  let M := L * c^a + 1
  have hp : 0 < M := add_pos (mul_pos hL (Real.rpow_pos_of_pos hc a)) zero_lt_one
  have hm : L * c^a < M := lt_add_one _
  have he := div_pos hδ hp
  obtain ⟨C,hC,h⟩ := ht (δ/M) he
  have hd : Tendsto (fun B : ℝ => c*B) atTop atTop := tendsto_id.const_mul_atTop hc
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ),hd.eventually h,
    (big_volume_mul hc hV).eventually (gt_mem_nhds hm)] with B hB h1 h2
  apply (div_le_div_of_nonneg_right h1 (big_scale_pos a b hB).le).trans
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left h2.le he.le).trans_eq (div_mul_cancel₀ _ hp.ne')

end Manin
