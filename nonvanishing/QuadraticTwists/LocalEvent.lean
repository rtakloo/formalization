import QuadraticTwists.ContinuitySet
import QuadraticTwists.CubeBox

/-! # Weighted event estimates for local eigenvalue conditions

The conclusion of Corollary 1.5 is stated for arbitrary nonnegative
population weights. Both the harmonic and the ordinary weights fit the
same argument on the compact cube. -/

noncomputable section
namespace QuadraticTwists.Arithmetic.Transfer
open Filter Finset MeasureTheory
open scoped Classical Topology

/-- Restore the convergent main term after a relative comparison. -/
theorem lower_add_limit {u v : ℕ → ℝ} {ρ m : ℝ}
    (h : Moments.Lower (fun k => u k - ρ * v k) 0)
    (ht : Tendsto v atTop (𝓝 m)) : Moments.Lower u (ρ * m) := by
  intro p hp
  obtain ⟨q, hpq, hq⟩ := exists_between hp
  filter_upwards [h (p - q) (sub_neg.mpr hpq), (ht.const_mul ρ).eventually_const_lt hq]
    with k hk hk'
  linarith

/-- Continuous tests and interval boxes for one choice of weights, event
and limiting density with respect to the product measure. -/
structure LocalResult (μ : Measure Segment) [IsProbabilityMeasure μ]
    (P : Finset ℕ) (g : Cube P → ℝ) {d : ℕ → ℕ}
    (x : ∀ k, Fin (d k) → Cube P) (w : ∀ k, Fin (d k) → ℝ)
    (s : ∀ k, Finset (Fin (d k))) (ρ : ℝ) : Prop where
  continuous_limit : ∀ G : Cube P → ℝ, Continuous G →
    Tendsto (fun k => ∑ i, w k i * G (x k i)) atTop
      (𝓝 (∫ z, G z * g z ∂(Measure.pi fun _ : ↥P => μ)))
  continuous_lower : ∀ G : Cube P → ℝ, Continuous G → (∀ z, 0 ≤ G z) →
    Moments.Lower (fun k => ∑ i ∈ s k, w k i * G (x k i))
      (ρ * (∫ z, G z * g z ∂(Measure.pi fun _ : ↥P => μ)))
  box : ∀ I : ↥P → Set Segment, (∀ p, Set.OrdConnected (I p)) →
    let B := Set.pi Set.univ I
    let m := ∫ z in B, g z ∂(Measure.pi fun _ : ↥P => μ)
    let F := fun k => ∑ i ∈ univ.filter (fun i => x k i ∈ B), w k i
    let R := fun k => ∑ i ∈ (s k).filter (fun i => x k i ∈ B), w k i
    Tendsto F atTop (𝓝 m) ∧ Moments.Lower R (ρ * m) ∧
      ((∀ p, (interior (I p)).Nonempty) → Moments.Lower (fun k => R k / F k) ρ)

/-- The two inputs are convergence on continuous tests and comparison on
nonnegative tests. Atomlessness removes interval endpoints. Positivity on
open sets makes division possible for boxes with nonempty interiors. -/
theorem local_result (μ : Measure Segment) [IsProbabilityMeasure μ] [NoAtoms μ]
    [Measure.IsOpenPosMeasure μ] (P : Finset ℕ) (g : Cube P → ℝ)
    (hg : Continuous g) (hg' : ∀ z, 0 < g z) {d : ℕ → ℕ}
    (x : ∀ k, Fin (d k) → Cube P) (w : ∀ k, Fin (d k) → ℝ)
    (hw : ∀ k i, 0 ≤ w k i) (s : ∀ k, Finset (Fin (d k))) {ρ : ℝ} (hr : 0 ≤ ρ)
    (hc : ∀ G : Cube P → ℝ, Continuous G →
      Tendsto (fun k => ∑ i, w k i * G (x k i)) atTop
        (𝓝 (∫ z, G z * g z ∂(Measure.pi fun _ : ↥P => μ))))
    (hsurplus : ∀ G : Cube P → ℝ, Continuous G → (∀ z, 0 ≤ G z) →
      Moments.Lower (fun k => (∑ i ∈ s k, w k i * G (x k i)) -
        ρ * (∑ i, w k i * G (x k i))) 0) :
    LocalResult μ P g x w s ρ := by
  have hl (G : Cube P → ℝ) (hG : Continuous G) (hpos : ∀ z, 0 ≤ G z) :=
    lower_add_limit (hsurplus G hG hpos) (hc G hG)
  refine ⟨hc, hl, fun I hi => ?_⟩
  obtain ⟨ht, hlb, hratio⟩ := continuity_set (Measure.pi fun _ : ↥P => μ) g hg hg'
    x w hw s hr hc hl (Set.pi Set.univ I) (box_measurable P I hi) (box_frontier μ P I hi)
  exact ⟨ht, hlb, fun h => hratio (box_positive μ P I h)⟩

end QuadraticTwists.Arithmetic.Transfer
