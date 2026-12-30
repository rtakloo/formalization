import Manin.SliceDirections
import Mathlib.Analysis.NormedSpace.HahnBanach.SeparatingDual
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Proposition 4.3, pp. 29–30. The compact families of directions in
(G) force divergence on each nonzero effective class. For (H), it suffices
to check divergence on a finite family generating the cone exactly. -/

namespace Manin

open Filter Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Perturb an interior functional in a direction taking value −1 at y. -/
theorem pairing_pos_of_interior_dualRegion {C : Set E} {u : E →L[ℝ] ℝ}
    (hu : u ∈ interior (dualRegion C)) {y : E} (hy : y ∈ C) (hne : y ≠ 0) :
    0 < u y := by
  obtain ⟨p, hp⟩ := SeparatingDual.exists_eq_one (R := ℝ) hne
  have hc : Continuous (fun r : ℝ => u - r • p) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hn : ∀ᶠ r : ℝ in 𝓝[>] 0, u - r • p ∈ dualRegion C :=
    hc.continuousWithinAt.preimage_mem_nhdsWithin
      (by simpa using mem_interior_iff_mem_nhds.mp hu)
  obtain ⟨r, hr, h⟩ := (eventually_mem_nhdsWithin.and hn).exists
  have hval := h y hy
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hp,
    mul_one, sub_nonneg] at hval
  exact lt_of_lt_of_le hr hval

/-- Pairings diverge uniformly on compact sets of interior directions.
The product filter imposes no restriction on the choice of direction in K. -/
theorem tendsto_pairing_uniform {C : Set E} {K : Set (E →L[ℝ] ℝ)} (hK : IsCompact K)
    (hsub : K ⊆ interior (dualRegion C)) {y : E} (hy : y ∈ C) (hne : y ≠ 0) :
    Tendsto (fun p : ℝ × K => (Real.log p.1 • (p.2 : E →L[ℝ] ℝ)) y)
      (atTop ×ˢ (⊤ : Filter K)) atTop := by
  refine tendsto_atTop.mpr fun L => ?_
  by_cases h : K.Nonempty
  · obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn h (ContinuousLinearMap.apply ℝ ℝ y).continuous.continuousOn
    have hpos := pairing_pos_of_interior_dualRegion (hsub hu) hy hne
    have hlog : Tendsto (fun p : ℝ × K => Real.log p.1) (atTop ×ˢ (⊤ : Filter K)) atTop :=
      Real.tendsto_log_atTop.comp tendsto_fst
    filter_upwards [hlog.eventually (eventually_ge_atTop (L / u y)),
      hlog.eventually (eventually_ge_atTop 0)] with p hp hp0
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul]
    exact ((div_le_iff₀ hpos).mp hp).trans (mul_le_mul_of_nonneg_left (hmin p.2.property) hp0)
  · exact Eventually.of_forall fun p => (h ⟨p.2, p.2.property⟩).elim

/-- The finite-generator criterion for a general filter of centers.
Exact nonnegative combinations are used here. The closure of the span
alone would not justify passing a lower bound through a varying functional. -/
theorem tendsto_pairing_iff_generators {ι : Type*} {l : Filter ι} {u : ι → (E →L[ℝ] ℝ)}
    {C : Set E} {S : Finset E} (hS : ∀ g ∈ S, g ∈ C ∧ g ≠ 0)
    (hgen : ∀ y ∈ C, ∃ c : E → ℝ, (∀ g ∈ S, 0 ≤ c g) ∧ y = ∑ g ∈ S, c g • g) :
    (∀ y ∈ C, y ≠ 0 → Tendsto (fun i => u i y) l atTop) ↔
      ∀ g ∈ S, Tendsto (fun i => u i g) l atTop := by
  refine ⟨fun h g hg => h g (hS g hg).1 (hS g hg).2, ?_⟩
  intro h y hy hne
  obtain ⟨c, hc, he⟩ := hgen y hy
  have hpos : ∃ g ∈ S, 0 < c g := by
    by_contra! hh
    apply hne
    rw [he]
    exact Finset.sum_eq_zero fun g hg => by rw [le_antisymm (hh g hg) (hc g hg), zero_smul]
  obtain ⟨g, hg, hcg⟩ := hpos
  have hnonneg : ∀ᶠ i in l, ∀ z ∈ S, 0 ≤ u i z := by
    rw [eventually_all_finset]
    exact fun z hz => (h z hz).eventually (eventually_ge_atTop 0)
  refine tendsto_atTop.mpr fun L => ?_
  filter_upwards [hnonneg, (h g hg).eventually (eventually_ge_atTop (L / c g))] with i hi hL
  rw [he, map_sum]
  simp only [map_smul, smul_eq_mul]
  exact ((div_le_iff₀' hcg).mp hL).trans (Finset.single_le_sum
    (f := fun z => c z * u i z) (fun z hz => mul_nonneg (hc z hz) (hi z hz)) hg)

end Manin
