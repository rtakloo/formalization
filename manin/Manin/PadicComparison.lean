import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Algebra.UniformRing
import Mathlib.Topology.UniformSpace.CompleteSeparated

/-! Comparison of two completions with the same norm on a dense subfield. -/

namespace Manin

theorem ringEquiv_of_dense_subfield {F K L : Type*} [Field F]
    [NormedField K] [CompleteSpace K] [NormedField L] [CompleteSpace L]
    (i : F →+* K) (j : F →+* L) (hi : DenseRange i) (hj : DenseRange j)
    (hn : ∀ r, ‖j r‖ = ‖i r‖) :
    ∃ e : K ≃+* L, Isometry e ∧ ∀ r, e (i r) = j r := by
  letI : MetricSpace F := MetricSpace.induced i i.injective inferInstance
  have h₁ : Isometry i := MetricSpace.isometry_induced i i.injective
  have he (x y : F) : dist (j x) (j y) = dist (i x) (i y) := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub, hn]
  have h₂ : Isometry j := Isometry.of_dist_eq fun x y => (he x y).trans (h₁.dist_eq x y)
  let g : K →+* L := IsDenseInducing.extendRingHom h₁.isUniformInducing hi h₂.uniformContinuous
  have hg (x : F) : g (i x) = j x :=
    (h₁.isUniformInducing.isDenseInducing hi).extend_eq h₂.continuous x
  have hc : Continuous g :=
    (uniformContinuous_uniformly_extend h₁.isUniformInducing hi h₂.uniformContinuous).continuous
  have hm : Isometry g := by
    refine Isometry.of_dist_eq fun x y => hi.induction_on₂ ?_ (fun a b => ?_) x y
    · exact isClosed_eq ((hc.comp continuous_fst).dist (hc.comp continuous_snd)) continuous_dist
    · rw [hg, hg]
      exact he a b
  have hs : Function.Surjective g := by
    intro y
    exact hj.induction_on y hm.isClosedEmbedding.isClosed_range (fun r => ⟨i r, hg r⟩)
  exact ⟨RingEquiv.ofBijective g ⟨hm.injective, hs⟩, hm, hg⟩

theorem padic_comparison (p : ℕ) [Fact p.Prime] {L : Type*}
    [NormedField L] [CompleteSpace L] [CharZero L]
    (hd : DenseRange (algebraMap ℚ L))
    (hn : ∀ r : ℚ, ‖(r : L)‖ = ‖(r : ℚ_[p])‖) :
    ∃ e : ℚ_[p] ≃+* L, Isometry e ∧ ∀ r : ℚ, e (r : ℚ_[p]) = (r : L) := by
  have h : DenseRange (algebraMap ℚ ℚ_[p]) := by
    refine Metric.denseRange_iff.mpr fun x ε hε => ?_
    obtain ⟨r, hr⟩ := Padic.rat_dense p x hε
    exact ⟨r, by rw [dist_eq_norm]; exact hr⟩
  exact ringEquiv_of_dense_subfield _ _ h hd hn

end Manin
