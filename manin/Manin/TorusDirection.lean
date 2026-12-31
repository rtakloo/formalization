import Manin.TranslationRanges

/-! Proposition 8.4 and the end of §9. Boundary coordinates on the kernel of
the logarithm give the common range for the translated limit. -/

namespace Manin

open Filter

variable {I V L : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup L] [NormedSpace ℝ L]

section

variable (D : (I → ℝ) ≃L[ℝ] V × L)

omit [Fintype I] in
theorem torus_direction :
    Tendsto (fun t => D.symm (t, 0)) (comap (fun t => D.symm (t, 0)) atTop) atTop :=
  tendsto_comap

theorem torus_direction_ray {w : I → ℝ} (hw : (D w).2 = 0) (hp : ∀ i, 0 < w i) :
    Tendsto (fun r : ℝ => r • (D w).1) atTop (comap (fun t => D.symm (t, 0)) atTop) := by
  have he (r : ℝ) : D.symm (r • (D w).1, 0) = r • w := by
    apply D.injective
    rw [D.apply_symm_apply, map_smul]
    refine Prod.ext rfl ?_
    change (0 : L) = r • (D w).2
    rw [hw, smul_zero]
  refine tendsto_comap_iff.mpr (tendsto_atTop.mpr fun b => ?_)
  simp only [Function.comp_apply, he]
  change ∀ᶠ r : ℝ in atTop, ∀ i, b i ≤ r * w i
  exact eventually_all.mpr fun i =>
    (eventually_ge_atTop (b i / w i)).mono fun _ hr => (div_le_iff₀ (hp i)).mp hr

theorem torus_direction_neBot (hw : ∃ w : I → ℝ, (D w).2 = 0 ∧ ∀ i, 0 < w i) :
    (comap (fun t => D.symm (t, 0)) atTop).NeBot := by
  obtain ⟨w, h, hp⟩ := hw
  exact (torus_direction_ray D h hp).neBot

theorem torus_direction_neBot_iff :
    (comap (fun t => D.symm (t, 0)) atTop).NeBot ↔
      ∃ w : I → ℝ, (D w).2 = 0 ∧ ∀ i, 0 < w i := by
  refine ⟨fun h => ?_, torus_direction_neBot D⟩
  letI := h
  obtain ⟨t, ht⟩ := ((torus_direction D).eventually_ge_atTop (fun _ : I => (1 : ℝ))).exists
  exact ⟨D.symm (t, 0), by rw [D.apply_symm_apply], fun i => zero_lt_one.trans_le (ht i)⟩

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : (I → ℝ) ≃L[ℝ] (E →L[ℝ] ℝ) × L) (a : I → E) {C : Set E}

/-- For the forward application of the expansion, effectivity and
nonvanishing already suffice, even without generation. -/
theorem torus_deep_escape (hcoord : ∀ t i, D.symm (t, 0) i = t (a i))
    (ha : ∀ i, a i ∈ C ∧ a i ≠ 0) :
    Tendsto (fun t => D.symm (t, 0)) (deepFilter C) atTop := by
  have h := tendsto_deepFilter_iff.mp (tendsto_id (x := deepFilter C))
  refine tendsto_atTop.mpr fun b => ?_
  change ∀ᶠ t in deepFilter C, ∀ i, b i ≤ D.symm (t, 0) i
  refine eventually_all.mpr fun i => ?_
  filter_upwards [(h _ (ha i).1 (ha i).2).eventually_ge_atTop (b i)] with t ht
  rw [hcoord]
  exact ht

/-- Any interior dual class provides the positive kernel vector. -/
theorem torus_direction_neBot_of_interior (hcoord : ∀ t i, D.symm (t, 0) i = t (a i))
    (ha : ∀ i, a i ∈ C ∧ a i ≠ 0) {t : E →L[ℝ] ℝ} (ht : t ∈ interior (dualRegion C)) :
    (comap (fun u => D.symm (u, 0)) atTop).NeBot := by
  refine torus_direction_neBot D ⟨D.symm (t, 0), by rw [D.apply_symm_apply], fun i => ?_⟩
  rw [hcoord]
  exact pairing_pos_of_interior_dualRegion ht (ha i).1 (ha i).2

/-- Exact generation allows repeated boundary classes in the chosen indexing. -/
theorem torus_direction_eq_deepFilter (hcoord : ∀ t i, D.symm (t, 0) i = t (a i))
    (ha : ∀ i, a i ∈ C ∧ a i ≠ 0)
    (hgen : ∀ y ∈ C, ∃ c : I → ℝ, (∀ i, 0 ≤ c i) ∧ y = ∑ i, c i • a i) :
    comap (fun t => D.symm (t, 0)) atTop = deepFilter C := by
  refine le_antisymm ?_ (torus_deep_escape D a hcoord ha).le_comap
  refine tendsto_id'.mp (tendsto_deepFilter_iff.mpr fun y hy hne => ?_)
  obtain ⟨c, hc, he⟩ := hgen y hy
  have hpos : ∃ i, 0 < c i := by
    by_contra! hn
    apply hne
    rw [he]
    exact Finset.sum_eq_zero fun i _ => by rw [le_antisymm (hn i) (hc i), zero_smul]
  obtain ⟨i, hi⟩ := hpos
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [(torus_direction D).eventually_ge_atTop 0,
    (torus_direction D).eventually_ge_atTop (fun _ : I => b / c i)] with t ht ht'
  change b ≤ t y
  rw [he, map_sum]
  simp only [map_smul, smul_eq_mul]
  have hnonneg (j : I) : 0 ≤ t (a j) := by
    rw [← hcoord]
    exact ht j
  have hbig : b / c i ≤ t (a i) := by
    rw [← hcoord]
    exact ht' i
  exact ((div_le_iff₀' hi).mp hbig).trans (Finset.single_le_sum
    (f := fun j => c j * t (a j)) (fun j _ => mul_nonneg (hc j) (hnonneg j)) (Finset.mem_univ i))

end Manin
