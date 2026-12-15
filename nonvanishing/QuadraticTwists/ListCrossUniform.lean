import QuadraticTwists.CrossMoment

/-! Uniform form of (20.4), for a finite expansion in local Hecke modes. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.CrossPad
open Filter Topology MeasureTheory Real TraceError
open QuadraticTwists.Exceptions DirichletCharacter
open scoped ContDiff

/-- A single threshold works for all pairs, all weights and all list sizes
above that threshold, subject to t ≤ K. No rate condition on t is needed. -/
theorem listcross (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (A : DoublePoisson.Formula) (H : FirstMoment.External) (hh : SecondStart.Hecke)
    (F : QuadraticTwists.Active.Fourier)
    (E : PrimeEstimates) (ho : OrderedAtOne) {C : ℝ} (hH : Ratio.Hadamard C)
    {δ M a : ℝ} (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a) (ha' : a < (1-2*δ)/4)
    {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hsup : ∀ u, 1 ≤ u → h u = 0)
    (S : Finset ℕ) (hS : ∀ r ∈ S, LocalIndex P r) (c : ℕ → ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ (R : Pair) (t : ℝ), N ≤ t → t ≤ K (left R) →
      (R.D₁.q:ℝ) ≤ M*K (left R)^δ → (R.D₂.q:ℝ) ≤ M*K (left R)^δ →
      (∀ s : ℂ, ‖s-1‖ ≤ radius a (K (left R)) t →
        LFunction (analyticPair R P hp).ψ.primitiveCharacter s ≠ 0) →
      |mean R.F (fun i => (∑ r ∈ S, c r * eigen R.F i r) * value R P a h i) -
        (if 1 ∈ S then c 1 else 0) * (∫ y in Set.Ioc (0:ℝ) 1, h y : ℝ)^2| < ε := by
  by_contra hn
  push_neg at hn
  choose R t hnt htK hi hj hz hbad using hn
  have ht : Tendsto t atTop atTop := tendsto_atTop_mono hnt tendsto_natCast_atTop_atTop
  have hk := tendsto_atTop_mono htK ht
  have hl := polynomial_limit R P hp A H hh F E ho hH hd hm ha ha' hk
    (Eventually.of_forall hi) (Eventually.of_forall hj) ht (Eventually.of_forall htK)
    (Eventually.of_forall hz) hs hc hsup S hS c
  obtain ⟨k,h⟩ := (Metric.tendsto_nhds.mp hl ε he).exists
  rw [Real.dist_eq] at h
  exact not_lt_of_ge (hbad k) h

end QuadraticTwists.Arithmetic.Sieve.CrossPad
