import Manin.RelativeMass
import Manin.SliceDivergence

/-! Proposition 9.2. For one fixed additive character use a family
of reductions with the same exponent vectors. No hypothesis about
the masses outside the chosen split places is needed. -/

namespace Manin
open MeasureTheory Filter Set

variable {ι I : Type*} {P : Set ι} {Q : Set ℕ} {q : ι → ℝ}
    {Y : ι → Type*} [∀ v, MeasurableSpace (Y v)]
    (ω : ∀ v, Measure (Y v)) [∀ v, IsFiniteMeasure (ω v)] (Ω : ∀ v, Set (Y v))
    {K : P → Type*} [∀ v, Field (K v)] [∀ v, Fintype (K v)] [∀ v, DecidableEq (K v)]
    {Z : P → Type*} [∀ v, Fintype (Z v)]
    {s : Finset I} {r d : ℕ} {n : I → Fin d → ℤ} {a : ∀ v, I → K v}

theorem relative_split_divergence
    (hdiv : ¬ Summable (fun p : Q => (p.val : ℝ)⁻¹))
    (hplace : ∀ᶠ p : Q in cofinite, ∃ v : P, q v = (p.val : ℝ))
    (hq : Tendsto (fun v : P => q v) cofinite atTop)
    (hn : Set.InjOn n (↑s : Set I))
    (hdata : ∀ᶠ v : P in cofinite,
      (Fintype.card (K v) : ℝ) = q v ∧ (∃ i ∈ s, a v i ≠ 0) ∧
      (3 : ℝ) / 4 * (q v) ^ r ≤ (Fintype.card (Z v) : ℝ) ∧
      (ω v).real univ ≤ 2 ∧
      ∃ D : Z v × {b : Fin d → (K v)ˣ // relativeLaurent s n (a v) b ≠ 0} → Set (Y v),
        Ω v = (⋃ i, D i) ∧ Pairwise (fun i j => Disjoint (D i) (D j)) ∧
        (∀ i, MeasurableSet (D i)) ∧ ∀ i, (ω v).real (D i) = 1 / (q v) ^ (r + d + 1)) :
    ¬ Summable (fun v => (peyreProbability (ω v)).real (Ω v)) := by
  intro hs
  apply split_norm_reciprocals_not_summable hdiv hplace
  refine Summable.of_norm_bounded_eventually
    (fun v : P => 8 * (peyreProbability (ω v)).real (Ω v)) ((hs.subtype P).mul_left 8) ?_
  filter_upwards [hdata,hq.eventually_ge_atTop (3 * (d : ℝ)),
    hq.eventually_ge_atTop (4 * (relativeDegree s n : ℝ) + 1)] with v h hd hD
  obtain ⟨hk,ha,hz,hw,D,hT,hdis,hm,he⟩ := h
  have hmin := relative_mass hk hn ha hd (by linarith) hz hT hdis hm he hw
  have hp : 0 ≤ q v := zero_le_one.trans (relative_units_card hk).2.le
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hp)]
  rw [one_div, mul_inv] at hmin
  linarith

end Manin
