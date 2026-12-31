import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! Corollary 6.4. Control of small right translations by an enlarged box
gives equicontinuity on the quotient. The comparison can be made before
summing over the rational points. -/

namespace Manin

open Filter Topology

variable {ι X G : Type*} {F : ι → X → ℂ} {A : ι → X → ℝ}

/-- Openness of the orbit map sends an identity neighborhood to a
neighborhood of the given point. The bound is uniform over all indices. -/
theorem nil_equicontinuous_of_variation [TopologicalSpace X] [One G] [TopologicalSpace G]
    (R : X → G → X) (h1 : ∀ x, R x 1 = x) (hopen : ∀ x, IsOpenMap (R x))
    (hA : ∃ D : ℝ, ∀ i x, A i x ≤ D)
    (hvar : ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝 (1 : G), ∀ i x,
      ‖F i (R x h) - F i x‖ ≤ ε * A i x) :
    Equicontinuous F := by
  obtain ⟨D, hD⟩ := hA
  intro x
  refine Metric.equicontinuousAt_iff_right.mpr fun ε hε => ?_
  have hN : 𝓝 x ≤ (𝓝 (1 : G)).map (R x) := by
    simpa only [h1] using (hopen x).nhds_le 1
  apply Eventually.filter_mono hN
  rw [eventually_map]
  have hpos : 0 < |D| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg D) zero_lt_one
  have ht := div_pos hε hpos
  filter_upwards [hvar _ ht] with h hh i
  rw [dist_comm, dist_eq_norm]
  have hlt : A i x < |D| + 1 := ((hD i x).trans (le_abs_self _)).trans_lt (lt_add_one _)
  exact (hh i x).trans_lt ((mul_lt_mul_of_pos_left hlt ht).trans_eq (div_mul_cancel₀ ε hpos.ne'))

variable [Group G] {p : G → X} {Γ : Subgroup G} {f : ι → G → ℂ} {a : ι → G → ℝ}
    (hf : ∀ i g, HasSum (fun γ : Γ => f i ((γ : G) * g)) (F i (p g)))
    (ha : ∀ i g, HasSum (fun γ : Γ => a i ((γ : G) * g)) (A i (p g)))

include hf ha

/-- Both sums use the same representative g before applying h. No
choice of a continuous section of the quotient is required. -/
theorem nil_periodized_variation {ε : ℝ} {h : G}
    (hv : ∀ i g, ‖f i (g * h) - f i g‖ ≤ ε * a i g) (i : ι) (g : G) :
    ‖F i (p (g * h)) - F i (p g)‖ ≤ ε * A i (p g) := by
  refine ((hf i (g * h)).sub (hf i g)).norm_le_of_bounded ((ha i g).mul_left ε) ?_
  intro γ
  simpa only [mul_assoc] using hv i ((γ : G) * g)

/-- Termwise variation near the identity and the uniform bound on the
periodized majorant suffice for equicontinuity. -/
theorem nil_periodized_equicontinuous [TopologicalSpace X] [TopologicalSpace G] [ContinuousMul G]
    (hp : Function.Surjective p) (ho : IsOpenMap p)
    (hA : ∃ D : ℝ, ∀ i x, A i x ≤ D)
    (hvar : ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝 (1 : G), ∀ i g,
      ‖f i (g * h) - f i g‖ ≤ ε * a i g) :
    Equicontinuous F := by
  let r := Function.surjInv hp
  have hr (x : X) : p (r x) = x := Function.surjInv_eq hp x
  refine nil_equicontinuous_of_variation (fun x h => p (r x * h))
    (fun x => by simp only [mul_one, hr]) (fun x => ho.comp (isOpenMap_mul_left (r x))) hA ?_
  intro ε hε
  filter_upwards [hvar ε hε] with h hv i x
  simpa only [hr] using nil_periodized_variation hf ha hv i (r x)

end Manin
