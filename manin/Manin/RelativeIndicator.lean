import Manin.NilScalar

/-! Conclusion of (S) after Proposition 9.2. A finite-coordinate
rectangle can be absorbed into the inverse height without changing
constancy along the other slices. Finiteness is only required after
applying the translated window. -/

namespace Manin

open MeasureTheory Set

variable {ι D : Type*} {Y : ι → Type*} {C : ∀ v, Set (Y v)}
    {y : D → (∀ v, Y v)} {H : D → ℝ} {S₀ : Finset ι}

noncomputable def relativeIndicator (C : ∀ v, Set (Y v)) (y : D → (∀ v, Y v))
    (H : D → ℝ) : D → ℝ :=
  (y ⁻¹' Set.pi Set.univ C).indicator H

theorem relative_rectangle_mem (hfull : ∀ j ∉ S₀, C j = Set.univ) (x : ∀ v, Y v) :
    x ∈ Set.pi Set.univ C ↔ ∀ j ∈ S₀, x j ∈ C j := by
  rw [Set.mem_univ_pi]
  refine ⟨fun h j _ => h j, fun h j => ?_⟩
  by_cases hj : j ∈ S₀
  · exact h j hj
  · rw [hfull j hj]
    exact Set.mem_univ _

theorem relative_indicator_nonneg (C : ∀ v, Set (Y v)) (y : D → (∀ v, Y v))
    (hH₀ : ∀ g, 0 ≤ H g) : ∀ g, 0 ≤ relativeIndicator C y H g :=
  fun g => Set.indicator_nonneg (fun x _ => hH₀ x) g

theorem relative_indicator_slice {Z G A₀ : Type*} {d : Z × G → D} {a : Z → A₀}
    {U : Set (A₀ × G)} {v : ι} (hfull : ∀ j ∉ S₀, C j = Set.univ) (hv : v ∉ S₀)
    (hHc : ∀ z g, (a z,g) ∈ U → ∀ k, (a z,k) ∈ U → H (d (z,g)) = H (d (z,k)))
    (hy : ∀ z g k j, j ≠ v → y (d (z,g)) j = y (d (z,k)) j) :
    ∀ z g, (a z,g) ∈ U → ∀ k, (a z,k) ∈ U →
      relativeIndicator C y H (d (z,g)) = relativeIndicator C y H (d (z,k)) := by
  intro z g hg k hk
  have he : d (z,g) ∈ y ⁻¹' Set.pi Set.univ C ↔ d (z,k) ∈ y ⁻¹' Set.pi Set.univ C := by
    rw [Set.mem_preimage, Set.mem_preimage, relative_rectangle_mem hfull,
      relative_rectangle_mem hfull]
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    rw [hy z g k j (fun h => hv (h ▸ hj))]
  by_cases h : d (z,g) ∈ y ⁻¹' Set.pi Set.univ C
  · simpa only [relativeIndicator, Set.indicator_of_mem h, Set.indicator_of_mem (he.mp h)]
      using hHc z g hg k hk
  · simp only [relativeIndicator, Set.indicator_of_not_mem h,
      Set.indicator_of_not_mem (mt he.mpr h)]

variable [MeasurableSpace D] {dg ν : Measure D}

theorem relative_rectangle_preimage [∀ v, MeasurableSpace (Y v)]
    (hC : ∀ j, MeasurableSet (C j)) (hfull : ∀ j ∉ S₀, C j = Set.univ)
    (hy : ∀ j, Measurable (fun g => y g j)) : MeasurableSet (y ⁻¹' Set.pi Set.univ C) := by
  have he : y ⁻¹' Set.pi Set.univ C = ⋂ j ∈ S₀, (fun g => y g j) ⁻¹' C j := by
    ext g
    simp only [Set.mem_preimage, relative_rectangle_mem hfull, Set.mem_iInter]
  rw [he]
  exact Finset.measurableSet_biInter S₀ fun j _ => (hC j).preimage (hy j)

theorem relative_indicator_measurable (hs : MeasurableSet (y ⁻¹' Set.pi Set.univ C))
    (hH : Measurable H) : Measurable (relativeIndicator C y H) :=
  hH.indicator hs

theorem relative_indicator_density (hν : ν = dg.withDensity (fun g => ENNReal.ofReal (H g)))
    (hs : MeasurableSet (y ⁻¹' Set.pi Set.univ C)) :
    ν.restrict (y ⁻¹' Set.pi Set.univ C) =
      dg.withDensity (fun g => ENNReal.ofReal (relativeIndicator C y H g)) := by
  have he : (fun g => ENNReal.ofReal (relativeIndicator C y H g)) =
      (y ⁻¹' Set.pi Set.univ C).indicator (fun g => ENNReal.ofReal (H g)) := by
    funext g
    by_cases hg : g ∈ y ⁻¹' Set.pi Set.univ C
    · simp only [relativeIndicator, Set.indicator_of_mem hg]
    · simp only [relativeIndicator, Set.indicator_of_not_mem hg, ENNReal.ofReal_zero]
  rw [hν, he, withDensity_indicator hs, restrict_withDensity hs]

variable {W : Type*} [NormedAddCommGroup W] {S : Set D}

theorem relative_indicator_window (hs : MeasurableSet S) (u : D → W) (ψ : W → ℝ) (t : W) :
    nilWindow (ν.restrict S) u ψ t = (nilWindow ν u ψ t).restrict S :=
  (restrict_withDensity hs _).symm

theorem relative_indicator_finite (hs : MeasurableSet S) (u : D → W) (ψ : W → ℝ) (t : W)
    (hfin : IsFiniteMeasure (nilWindow ν u ψ t)) :
    IsFiniteMeasure (nilWindow (ν.restrict S) u ψ t) := by
  rw [relative_indicator_window hs u ψ t]
  exact isFiniteMeasure_restrict.mpr (measure_ne_top _ _)

end Manin
