import Manin.NilTubeAt

/-! Proposition 11.2. In the single-place averaging argument the normalized
indicator of a height ball is a measurable density, constant along the tube.
The window in the general chart lemma can therefore be left equal to one. -/
namespace Manin

open MeasureTheory ProbabilityTheory Set Topology
open scoped Classical

variable {D : Type*} [MeasurableSpace D] {dg : Measure D}

/-- A real-valued density for the conditional measure. On a null event
the restriction itself vanishes. Infinite mass gives the zero scalar. -/
theorem big_cond_density {S : Set D} (hs : MeasurableSet S) :
    dg.withDensity (fun g =>
      ENNReal.ofReal (S.indicator (fun _ => ((dg S)⁻¹).toReal) g)) = cond dg S := by
  have he : (fun g => ENNReal.ofReal (S.indicator (fun _ => ((dg S)⁻¹).toReal) g)) =
      S.indicator (fun _ => ENNReal.ofReal ((dg S)⁻¹).toReal) := by
    funext g
    by_cases hg : g ∈ S <;> simp [hg]
  rw [he,withDensity_indicator hs,withDensity_const,ProbabilityTheory.cond]
  by_cases hz : dg S = 0
  · rw [Measure.restrict_eq_zero.mpr hz,smul_zero,smul_zero]
  · rw [ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hz)]

variable {ι X C : Type*} {Y : ι → Type*} {G : Type}
    [MeasurableSpace G] [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [BorelSpace G] [MeasurableMul G]
    {π : Measure X} [IsProbabilityMeasure π] [π.IsOpenPosMeasure]
    [∀ v, TopologicalSpace (Y v)] [∀ v, CompactSpace (Y v)] [∀ v, T2Space (Y v)]
    {H : D → ℝ} {U : Set G} {x : D → X} {y : D → (∀ v, Y v)} {v : ι} {η : G → Y v}
    {R : C → X → X} {χ : C → ℂ} {L : ι → Set (X → X)}
    {bad : Finset ι} {ρ : ℝ}

theorem big_slice_of_tube (hH : Measurable H) (hη : IsOpenEmbedding η)
    (hv : v ∉ bad) (hρ : 0 ≤ ρ)
    (h : NilTubeAt dg π x y H R χ L bad ρ v η U) :
    SliceAt π x y (fun B : ℝ => ProbabilityTheory.cond dg {g | H g ≤ B})
      R χ L bad ρ v (η '' U) := by
  obtain ⟨Z,_,m,μ,d,T,A,hm,hμ,hh,hd,hmap,hc,ho,huc,hy,hyη,hT,hr,hact,hphase,hcomm,hsq⟩ := h
  obtain ⟨B,hB,hout,hf,hstep⟩ := exists_tube_operator A hc ho hη.injective
    hη.isOpenMap hη.continuous hv hρ hT hr hphase hcomm hsq
  refine ⟨B,hB,hstep,fun F hF b => ?_⟩
  let S := {g | H g ≤ b}
  have hs : MeasurableSet S := measurableSet_le hH measurable_const
  let f : D → ℝ := S.indicator (fun _ => ((dg S)⁻¹).toReal)
  have hfm : Measurable f := measurable_const.indicator hs
  have hfn : ∀ g, 0 ≤ f g := by
    intro g
    by_cases hg : g ∈ S
    · unfold f
      rw [indicator_of_mem hg]
      exact ENNReal.toReal_nonneg
    · simp [f,hg]
  have hfc : ∀ z, ∀ g ∈ U, ∀ k ∈ U, f (d (z,g)) = f (d (z,k)) := by
    intro z g hg k hk
    simp only [f,Set.indicator,S,Set.mem_setOf_eq,huc z g hg k hk]
  have he : (dg.withDensity (fun g => ENNReal.ofReal (f g))).withDensity
      (fun _ => ENNReal.ofReal (1 : ℝ)) = ProbabilityTheory.cond dg S := by
    rw [withDensity_const,ENNReal.ofReal_one,one_smul]
    exact big_cond_density hs
  change SliceSplit (ProbabilityTheory.cond dg S) x y (fun w => ⇑(sliceRep π w)) F
    (admissible π R χ (sliceLevel L) bad) v
  rw [← he]
  refine sliceSplit_of_window_action π A (ψ := fun _ : ℝ => 1) hd hmap hfm hfn
    hH continuous_const (fun _ => zero_le_one) ho hc hfc huc hy hη.injective hyη ?_
    (by rw [hF]; exact hout) (by rw [hF]; exact hf) hT (fun f k => hr k f) hact b
  intro J w hw
  obtain ⟨g,hg,_⟩ := admissible_phase hw
  exact ⟨g,hg⟩

end Manin
