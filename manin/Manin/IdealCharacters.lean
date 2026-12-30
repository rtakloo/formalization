import Manin.IdealLimit
import Manin.RayClassCount
import Manin.HeckeSplit
import Manin.PowerError
import Mathlib.GroupTheory.OrderOfElement

/-! The one-dimensional cases of §3, Lemma 3.3. The real asymptotic
for each ray class is a consequence of a power-saving count. The general
character case still needs the three analytic asymptotics of Lemma 8.1. -/

namespace Manin

open MeasureTheory Topology Filter

variable {P H : Type*} [Fintype H] [DecidableEq H] {c : P → H}
    {N : P → ℝ} {W : ℝ → Finset P} {ρ : ℝ} {ψ : ℝ → ℂ}

theorem rayClassCount_of_power_saving {δ : ℝ} (hd : 0 < δ)
    (h : ∀ j, ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
      |(((W X).filter fun i => c i = j).card : ℝ) - (ρ / Fintype.card H) * X| ≤
        C * X ^ (1 - δ)) :
    RayClassCount W c ρ := by
  intro j
  obtain ⟨C,hC⟩ := h j
  exact tendsto_count_of_power_saving hd hC

/-- A finite-order character descending to the specified ray class group.
All exponents and normalization identities must be matched at application. -/
theorem tendsto_ray_series_of_power_saving [CommGroup H] {δ : ℝ}
    (hN : ∀ i, 1 ≤ N i) (hW : ∀ X i, i ∈ W X ↔ N i ≤ X)
    (hd : 0 < δ)
    (h : ∀ j, ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
      |(((W X).filter fun i => c i = j).card : ℝ) - (ρ / Fintype.card H) * X| ≤
        C * X ^ (1 - δ))
    (χ : H →* ℂ) [Decidable (χ = 1)] (hc : Continuous ψ) (hk : HasCompactSupport ψ) :
    (∀ t : ℝ, Summable fun i => χ (c i) / (N i : ℂ) * ψ (Real.log (N i) - t)) ∧
    Tendsto (fun t : ℝ => ∑' i, χ (c i) / (N i : ℂ) * ψ (Real.log (N i) - t))
      atTop (𝓝 ((if χ = 1 then (ρ : ℂ) else 0) * ∫ x, ψ x)) := by
  classical
  exact tendsto_ray_class_series hN hW (rayClassCount_of_power_saving hd h) χ hc hk

theorem tendsto_hecke_series {χ : P → ℂ} (hN : ∀ i, 1 ≤ N i)
    (hW : ∀ X i, i ∈ W X ↔ N i ≤ X) (hn : ∀ i, ‖χ i‖ = 1)
    (h : ∀ z ∈ ({0, 1, Complex.I} : Set ℂ),
      Tendsto (fun X : ℝ => (∑ i ∈ W X, (1 + (z * χ i).re)) / X) atTop (𝓝 ρ))
    (hc : Continuous ψ) (hk : HasCompactSupport ψ) :
    Tendsto (fun t : ℝ => ∑' i, χ i / (N i : ℂ) * ψ (Real.log (N i) - t))
      atTop (𝓝 0) := by
  classical
  obtain ⟨hcnt,hχ⟩ := tendsto_hecke_split h
  simpa only [zero_mul] using
    (tendsto_ideal_series hN hW hcnt (fun i => (hn i).le) hχ hc hk).2

/-- A missing index contributes an untranslated unit mass at zero. -/
theorem tendsto_missing_coordinate (hk : HasCompactSupport ψ) :
    Tendsto (fun t : ℝ => ∫ x, ψ (x - t) ∂Measure.dirac (0 : ℝ)) atTop (𝓝 0) := by
  obtain ⟨L,hL⟩ := (show IsCompact (tsupport ψ) from hk).bddBelow
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (-L)] with t ht
  rw [integral_dirac, zero_sub]
  by_contra h
  have hm : -t ∈ tsupport ψ := subset_closure (Ne.symm h)
  linarith [hL hm]

end Manin
