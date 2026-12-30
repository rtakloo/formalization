import Manin.Brauer
import Manin.Untwisted
import Manin.VolumeBound

/-! Lemma 2.1 and the unramified terms of Proposition 3.1. This finite
group represents Br_X only. Classes outside it can still contribute
to the separate ramified assertion of Proposition 3.1. -/

namespace Manin

open MeasureTheory Set Filter Topology

variable {A B Y W : Type*} [TopologicalSpace A] [Fintype B] [AddCommGroup B]

/-- The evaluation identities and continuity required on the compactification. -/
structure BrauerEvaluations (ev : B → A → ℂ) : Prop where
  zero : ∀ a, ev 0 a = 1
  add : ∀ c d a, ev (c+d) a = ev c a * ev d a
  continuous : ∀ c, Continuous (ev c)

variable [MeasurableSpace A] [MeasurableSpace Y] [NormedAddCommGroup W] [MeasurableSpace W]
    {ev : B → A → ℂ} {ν : Measure Y} {ξ : Y → A} {u : Y → W} {ω : Measure A} {dw : Measure W}

omit [Fintype B] in
/-- The unramified terms can be absorbed into the continuous adelic
test. The reverse implication uses the trivial character alone. -/
theorem untwisted_iff_unramified [Preorder W] (he : BrauerEvaluations ev) :
    UntwistedLimit ν ξ u ω dw ↔
      ∀ (c : B) (φ : A → ℂ) (g : W → ℝ), Continuous φ → Continuous g → HasCompactSupport g →
        Tendsto (fun t => ∫ y, φ (ξ y) * ev c (ξ y) * (g (u y - t) : ℂ) ∂ν) atTop
          (𝓝 ((∫ a, φ a * ev c a ∂ω) * ((∫ w, g w ∂dw : ℝ) : ℂ))) := by
  constructor
  · exact fun h c φ g hφ hg hc => h _ g (hφ.mul (he.continuous c)) hg hc
  intro h φ g hφ hg hc
  simpa only [he.zero, mul_one] using h 0 φ g hφ hg hc

/-- Integrate the character identity over translated windows of the open
orbit. The box estimate gives integrability without finiteness of ν. -/
theorem sum_integral_brauer_box [OpensMeasurableSpace A] [CompactSpace A] [BorelSpace W]
    (he : BrauerEvaluations ev) (hb : VolumeBoxBound ν u)
    (hξ : Measurable ξ) (hu : Measurable u) {φ : A → ℂ} {g : W → ℝ}
    (hφ : Continuous φ) (hg : Continuous g) (hc : HasCompactSupport g) (t : W) :
    (∑ c, ∫ y, φ (ξ y) * ev c (ξ y) * (g (u y - t) : ℂ) ∂ν) =
      (Fintype.card B : ℂ) * ∫ y in ξ ⁻¹' brauerSet ev, φ (ξ y) * (g (u y - t) : ℂ) ∂ν := by
  have hs := hξ (isClopen_brauerSet he.zero he.add he.continuous).isClosed.measurableSet
  have hi (c : B) := integrable_box_test hb hξ hu (hφ.mul (he.continuous c)) hg hc t
  have hz := sum_integral_brauer (μ := ν) (f := fun y => φ (ξ y) * (g (u y - t) : ℂ))
    he.zero he.add hs (fun c => by
      simp only [mul_right_comm _ (_ : ℂ) (ev c _)]
      exact hi c)
  rw [← hz]
  refine Finset.sum_congr rfl fun c _ => integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact mul_right_comm _ _ _

end Manin
