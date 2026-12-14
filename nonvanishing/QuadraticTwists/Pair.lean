import QuadraticTwists.Overlap
import QuadraticTwists.Projection

/-! # From the projected moments to joint nonvanishing (§§14–17)
The number-theoretic task is to build witnesses for PairData. These are
moment bounds on actual functions, with no probability of intersection
among the assumptions. The lemmas apply to a conditioned law as well.
-/
noncomputable section
open Real Finset Filter Topology
namespace QuadraticTwists
open Projection

/-- P₁ and P₂ are the prime parts. D₁ and D₂ are the semiprime parts. -/
def Components (r : Row) (A B : ℝ) : Prop :=
  0 ≤ A ∧ 0 ≤ B ∧ ∃ P₁ P₂ D₁ D₂ : Fin r.n → ℝ,
    (∀ i, r.t i = 2 + P₁ i + P₂ i + D₁ i + D₂ i) ∧
    r.law.moment 4 P₁ ≤ A^4 ∧ r.law.moment 4 P₂ ≤ A^4 ∧
    r.law.moment 3 D₁ ≤ B^3 ∧ r.law.moment 3 D₂ ≤ B^3

def envelope (p A B : ℝ) :=
  2 * √p + (A+A) * p^(1/4 : ℝ) + (B+B) * p^(1/6 : ℝ)

/-- A finite version of (15.2), before taking a limit. -/
theorem components_bound {r : Row} {A B p : ℝ} (h : Components r A B)
    (s : Finset (Fin r.n)) (hs : r.law.mass s ≤ p) :
    r.law.norm s r.t ≤ envelope p A B := by
  obtain ⟨ha,hb,P,Q,D,E,ht,hP,hQ,hD,hE⟩ := h
  have hp := r.law.mass_nonneg s
  have h4 := Real.rpow_le_rpow hp hs (by norm_num : (0:ℝ) ≤ 1/4)
  have h6 := Real.rpow_le_rpow hp hs (by norm_num : (0:ℝ) ≤ 1/6)
  have v₁ := (r.law.norm_le_fourth s P ha hP).trans (mul_le_mul_of_nonneg_left h4 ha)
  have v₂ := (r.law.norm_le_fourth s Q ha hQ).trans (mul_le_mul_of_nonneg_left h4 ha)
  have v₃ := (r.law.norm_le_third s D hb hD).trans (mul_le_mul_of_nonneg_left h6 hb)
  have v₄ := (r.law.norm_le_third s E hb hE).trans (mul_le_mul_of_nonneg_left h6 hb)
  have h₂ := r.law.norm_triangle s (fun _ => 2) P
  rw [r.law.norm_const_two] at h₂
  have h₃ := r.law.norm_triangle s (fun i => 2 + P i) Q
  have h₄ := r.law.norm_triangle s (fun i => 2 + P i + Q i) D
  have h₅ := r.law.norm_triangle s (fun i => 2 + P i + Q i + D i) E
  rw [funext ht]
  unfold envelope
  linarith only [v₁,v₂,v₃,v₄,h₂,h₃,h₄,h₅,Real.sqrt_le_sqrt hs]

def Row.inner (r : Row) := r.law.avg fun i => r.t i * (r.v i + r.w i)

theorem Row.expand (r : Row) :
    r.residual = r.law.sq univ r.v + r.law.sq univ r.w + 2 * r.mixed -
                 2 * r.inner + r.law.sq univ r.t := by
  unfold residual Law.sq mixed inner Law.avg
  simp only [Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- Inputs from Proposition 12.1 and Lemma 14.1 after normalization.
All limits share one sequence (which may itself be a subsequence). -/
structure PairData (R : ℕ → Row) : Prop where
  v2 : Tendsto (fun k => (R k).law.sq univ (R k).v) atTop (𝓝 (1 + 1/θ))
  w2 : Tendsto (fun k => (R k).law.sq univ (R k).w) atTop (𝓝 (1 + 1/θ))
  mixed : Tendsto (fun k => (R k).mixed) atTop (𝓝 1)
  inner : Tendsto (fun k => (R k).inner) atTop (𝓝 (4 + 2*c))
  t2 : Tendsto (fun k => (R k).law.sq univ (R k).t) atTop (𝓝 (4 + 2*c))
  cells : ∃ A B : ℕ → ℝ, Tendsto A atTop (𝓝 1.26) ∧ Tendsto B atTop (𝓝 2.29) ∧
          ∀ᶠ k in atTop, Components (R k) (A k) (B k)

namespace PairData
variable {R : ℕ → Row} (H : PairData R)
include H

theorem overlap : OverlapData R (2/θ - 2*c) := by
  refine ⟨?_,H.mixed,?_⟩
  · let b := √(1 + 1 / θ)
    refine ⟨b + b + 1,?_⟩
    have h : Tendsto (fun k => (R k).sizeBound) atTop (𝓝 (b+b)) :=
      H.v2.sqrt.add H.w2.sqrt
    exact (h.eventually (Iio_mem_nhds
      (show b+b < b+b+1 by linarith))).mono fun _ hk => le_of_lt hk
  · simp_rw [Row.expand]
    have h := (((H.v2.add H.w2).add (H.mixed.const_mul 2)).sub
      (H.inner.const_mul 2)).add H.t2
    convert h using 2
    ring

/-- The numerical joint lower bound holds already with a fixed strictly
positive cutoff on both absolute mollified values. -/
theorem positive_threshold :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, 1 / 10^16 < (R k).prob a := by
  let p : ℝ := 1/10^16
  obtain ⟨A,B,hA,hB,hcells⟩ := H.cells
  have hM : Tendsto (fun k => envelope p (A k) (B k)) atTop (𝓝 (small p)) := by
    have hc : Tendsto (fun _ : ℕ => 2 * √p) atTop (𝓝 (2 * √p)) := tendsto_const_nhds
    have h := (hc.add ((hA.add hA).mul_const (p^(1/4:ℝ)))).add
      ((hB.add hB).mul_const (p^(1/6:ℝ)))
    rw [show small p = 2 * √p + (1.26+1.26)*p^(1/4:ℝ) +
        (2.29+2.29)*p^(1/6:ℝ) by unfold small; ring]
    exact h
  apply H.overlap.force hM
  · have hsmall := small_lt (p := p) (by unfold p; positivity) le_rfl
    linarith only [hsmall,residual_gap]
  · exact hcells.mono fun _ h => components_bound h


/-- Analytic input to a conditional version of Theorem 1.1. Only the
zero implication of the relation V = LM/normalization is needed. -/
theorem joint_nonzero (X Y : ∀ k, Fin (R k).n → ℂ)
    (hx : ∀ k i, X k i = 0 → (R k).v i = 0)
    (hy : ∀ k i, Y k i = 0 → (R k).w i = 0) :
    1 / 10^16 ≤ liminf (fun k => (R k).law.mass
      (univ.filter fun i => X k i * Y k i ≠ 0)) atTop := by
  obtain ⟨a,ha,h⟩ := H.positive_threshold
  refine mass_liminf (fun k => (R k).law.mass_nonneg _)
    (fun k => (R k).law.mass_le_one _) ?_
  filter_upwards [h] with k hk
  apply hk.le.trans
  apply (R k).law.mass_mono
  intro i hi
  obtain ⟨hv,hw⟩ := le_min_iff.mp (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _,fun he => ?_⟩
  rcases mul_eq_zero.mp he with h₁|h₂
  · rw [hx k i h₁,abs_zero] at hv
    exact not_le_of_gt ha hv
  · rw [hy k i h₂,abs_zero] at hw
    exact not_le_of_gt ha hw

/-- Passage out of a conditioning event. The law of R is the conditional
law under μ on D. The approximating event D can depend on k. The good
set inside D lies in the target event, apart from a vanishing error.
For applications to rectangles, z is the limiting mass of an inner box. -/
theorem uncondition
    (μ : ∀ k, Law (R k).n)
    (D E : ∀ k, Finset (Fin (R k).n)) {z : ℝ}
    (hz : Tendsto (fun k => (μ k).mass (D k)) atTop (𝓝 z))
    (hc : ∀ᶠ k in atTop, ∀ S,
      (μ k).mass (D k ∩ S) = (μ k).mass (D k) * (R k).law.mass S)
    (compare : ∀ a : ℝ, 0 < a →
      Tendsto (fun k => (μ k).mass ((D k ∩ (R k).good a) \ E k)) atTop (𝓝 0)) :
    z * (1/10^16) ≤ liminf (fun k => (μ k).mass (E k)) atTop := by
  obtain ⟨a,ha,hp⟩ := H.positive_threshold
  rw [le_liminf_iff (isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun k => (μ k).mass_le_one (E k))).isCoboundedUnder_ge
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun k =>
        (μ k).mass_nonneg (E k)))]
  intro p hlt
  have ev := ((hz.mul_const (1/10^16)).sub (compare a ha)).eventually_const_lt
    (show p < z * (1/10^16) - 0 by simpa using hlt)
  filter_upwards [ev,hp,hc] with k hk hkp hkc
  let S := D k ∩ (R k).good a
  have hsum : (μ k).mass (S \ E k) + (μ k).mass (S ∩ E k) = (μ k).mass S := by
    have hdis : Disjoint (S \ E k) (S ∩ E k) :=
      disjoint_left.mpr fun i hi hj => (mem_sdiff.mp hi).2 (mem_inter.mp hj).2
    have hu : (S \ E k) ∪ (S ∩ E k) = S := by
      ext i
      simp only [mem_union, mem_sdiff, mem_inter]
      tauto
    unfold Law.mass
    rw [← Finset.sum_union hdis, hu]
  have hsub : (μ k).mass (S ∩ E k) ≤ (μ k).mass (E k) :=
    (μ k).mass_mono (inter_subset_right)
  have hp' : (μ k).mass (D k) * (1/10^16) ≤ (μ k).mass S := by
    unfold S
    rw [hkc]
    exact mul_le_mul_of_nonneg_left hkp.le ((μ k).mass_nonneg _)
  change p < (μ k).mass (D k) * (1/10^16) - (μ k).mass (S \ E k) at hk
  linarith only [hsum,hsub,hp',hk]

end PairData
end QuadraticTwists
