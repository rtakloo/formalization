import Manin.EtaleContinuous
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.LocallyConstant.Basic

/-! §6.3. Continuity at every precision and continuity of the inverse
coordinates on one residue fiber of a formally unramified chart. -/

namespace Manin

open Filter IsLocalRing
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {X : Type*} [TopologicalSpace X]

theorem padic_continuous_iff_locallyConstant (x : X → ℤ_[p]) :
    Continuous x ↔ ∀ n : ℕ, IsLocallyConstant (fun t =>
      Ideal.Quotient.mk (maximalIdeal ℤ_[p] ^ n) (x t)) := by
  have he (s t : X) (n : ℕ) :
      Ideal.Quotient.mk (maximalIdeal ℤ_[p] ^ n) (x s) =
        Ideal.Quotient.mk (maximalIdeal ℤ_[p] ^ n) (x t) ↔
      dist (x s) (x t) ≤ (p : ℝ) ^ (-(n : ℤ)) := by
    rw [Ideal.Quotient.eq, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
      ← PadicInt.norm_le_pow_iff_mem_span_pow, dist_eq_norm]
  constructor
  · intro h n
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    filter_upwards [Metric.tendsto_nhds.mp (h.tendsto t) _ (zpow_pos hp (-(n : ℤ)))] with s hs
    exact (he s t n).mpr hs.le
  · intro h
    refine continuous_iff_continuousAt.mpr fun t => Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨n,hn⟩ := PadicInt.exists_pow_neg_lt p hε
    filter_upwards [(h n).eventually_eq t] with s hs
    exact ((he s t n).mp hs).trans_lt hn

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FormallyUnramified R A]

theorem padic_continuous_of_unramified (f : X → A →+* ℤ_[p])
    (hI : ∀ s t a, f s a - f t a ∈ maximalIdeal ℤ_[p])
    (hR : ∀ r : R, Continuous (fun t => f t (algebraMap R A r))) (a : A) :
    Continuous (fun t => f t a) := by
  have hc : IsClosed (maximalIdeal ℤ_[p] : Set ℤ_[p]) := by
    have hl := (padic_continuous_iff_locallyConstant (p := p) id).mp continuous_id 1
    rw [pow_one] at hl
    simpa only [id_eq, Ideal.Quotient.eq_zero_iff_mem, Set.setOf_mem_eq] using
      hl.isClosed_fiber 0
  exact continuous_of_formally_unramified hc f hI hR a

end Manin
