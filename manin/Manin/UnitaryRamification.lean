import Manin.UnitaryTest

/-! A10. A continuous unitary character kills the entire product of
local unit groups outside finitely many places. -/

namespace Manin

open NumberField IsDedekindDomain Filter Topology
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

/-- The archimedean components and the components in T are fixed at one.
All remaining coordinates may range independently over the local units. -/
theorem unitary_tail_units {χ : NarrowIdele K →* ℂ}
    (hc : Continuous χ) (hn : ∀ x, ‖χ x‖ = 1) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 K)), ∀ x : NarrowIdele K, x.val.1 = 1 →
      (∀ v : HeightOneSpectrum (𝓞 K), Valued.v (x.val.2 v) = 1) →
      (∀ v ∈ T, x.val.2 v = 1) → χ x = 1 := by
  classical
  have hsmall : ∃ T : Finset (HeightOneSpectrum (𝓞 K)), ∀ x : NarrowIdele K, x.val.1 = 1 →
      (∀ v : HeightOneSpectrum (𝓞 K), Valued.v (x.val.2 v) = 1) →
      (∀ v ∈ T, x.val.2 v = 1) → ‖χ x - 1‖ < 1 := by
    by_contra! h
    choose x hi hu ht hbad using h
    have hx : Tendsto x atTop (𝓝 1) := by
      refine narrow_idele_tendsto hi hu ?_
      intro v
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ({v} : Finset (HeightOneSpectrum (𝓞 K)))] with T hT
      exact (ht T v (hT (Finset.mem_singleton_self v))).symm
    have hy : Tendsto (fun T => χ (x T)) atTop (𝓝 1) := by
      simpa only [map_one, Function.comp_def] using (hc.tendsto 1).comp hx
    obtain ⟨T, hclose⟩ := (hy.eventually (Metric.ball_mem_nhds _ zero_lt_one)).exists
    rw [dist_eq_norm] at hclose
    exact (not_lt_of_ge (hbad T)) hclose
  obtain ⟨T, hT⟩ := hsmall
  refine ⟨T, fun x hi hu ht => unitary_small_powers (hn x) ?_⟩
  intro n
  have hp (m : ℕ) : (x ^ m).val.1 = 1 ∧
      ∀ v : HeightOneSpectrum (𝓞 K), (x ^ m).val.2 v = x.val.2 v ^ m := by
    induction m with
    | zero =>
      rw [pow_zero]
      exact ⟨rfl, fun v => (pow_zero _).symm⟩
    | succ m ih =>
      rw [pow_succ]
      constructor
      · change (x ^ m).val.1 * x.val.1 = 1
        rw [ih.1, hi, one_mul]
      · intro v
        change (x ^ m).val.2 v * x.val.2 v = _
        rw [ih.2, pow_succ]
  rw [← map_pow]
  apply hT _ (hp n).1
  · intro v
    rw [(hp n).2, map_pow, hu, one_pow]
  · intro v hv
    rw [(hp n).2, ht v hv, one_pow]

/-- Every modulus covering the same finite exceptional set suffices. -/
theorem unitary_finite_ramification {χ : NarrowIdele K →* ℂ}
    (hc : Continuous χ) (hn : ∀ x, ‖χ x‖ = 1) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 K)), ∀ q : (Ideal (𝓞 K))⁰,
      (∀ v ∈ T, v.asIdeal ∣ q.val) → NarrowUnramified q χ := by
  obtain ⟨T, hT⟩ := unitary_tail_units hc hn
  refine ⟨T, fun q hq v hv x hi hu hx => hT x hi ?_ ?_⟩
  · intro w
    by_cases hw : w = v
    · exact hw.symm ▸ hu
    · rw [hx w hw, map_one]
  · intro w hw
    exact hx w (fun he => hv (he ▸ hq w hw))

end Manin
