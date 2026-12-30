import Manin.Removal
import Manin.Directions

/-! The direction ranges for (4.1). The product filter puts no
restriction on the direction within the specified compact set. The
stronger filter used for (S) and (H) tests every nonzero effective class. -/

namespace Manin

open Filter Set MeasureTheory Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}

/-- Centers escaping along all nonzero effective classes. -/
noncomputable def deepFilter (C : Set E) : Filter (E →L[ℝ] ℝ) :=
  ⨅ y ∈ C, ⨅ _ : y ≠ 0, comap (fun t : E →L[ℝ] ℝ => t y) atTop

theorem tendsto_deepFilter_iff {ι : Type*} {l : Filter ι} {t : ι → (E →L[ℝ] ℝ)} :
    Tendsto t l (deepFilter C) ↔ ∀ y ∈ C, y ≠ 0 → Tendsto (fun i => t i y) l atTop := by
  simp only [deepFilter, tendsto_iInf, tendsto_comap_iff, Function.comp_def]

theorem tendsto_deepFilter_of_compact {J : Set (E →L[ℝ] ℝ)}
    (hJ : IsCompact J) (hs : J ⊆ interior (dualRegion C)) :
    Tendsto (fun p : ℝ × J => Real.log p.1 • (p.2 : E →L[ℝ] ℝ))
      (atTop ×ˢ (⊤ : Filter J)) (deepFilter C) :=
  tendsto_deepFilter_iff.mpr fun _ hy hne => tendsto_pairing_uniform hJ hs hy hne

theorem tendsto_deepFilter_iff_generators {ι : Type*} {l : Filter ι}
    {t : ι → (E →L[ℝ] ℝ)} {G : Finset E} (hG : ∀ g ∈ G, g ∈ C ∧ g ≠ 0)
    (hgen : ∀ y ∈ C, ∃ c : E → ℝ, (∀ g ∈ G, 0 ≤ c g) ∧ y = ∑ g ∈ G, c g • g) :
    Tendsto t l (deepFilter C) ↔ ∀ g ∈ G, Tendsto (fun i => t i g) l atTop :=
  tendsto_deepFilter_iff.trans (tendsto_pairing_iff_generators hG hgen)

variable {P A : Type*} [MeasurableSpace A] [TopologicalSpace A] [MeasurableSpace (E →L[ℝ] ℝ)]
    {D : CountingData P A (E →L[ℝ] ℝ)} {dt : Measure (E →L[ℝ] ℝ)}

/-- The common range of all three cases. -/
def CompactTranslated (D : CountingData P A (E →L[ℝ] ℝ)) (dt : Measure (E →L[ℝ] ℝ))
    (C : Set E) : Prop :=
  ∀ J : Set (E →L[ℝ] ℝ), IsCompact J → J ⊆ interior (dualRegion C) →
    TranslatedAlong D dt (atTop ×ˢ (⊤ : Filter J))
      (fun p : ℝ × J => Real.log p.1 • (p.2 : E →L[ℝ] ℝ))

theorem compactTranslated_of_deep (ht : TranslatedAlong D dt (deepFilter C) id) :
    CompactTranslated D dt C := by
  intro J hJ hs
  have ht' := translatedAlong_comp ht (tendsto_deepFilter_of_compact hJ hs)
  exact ht'

/-- The singleton compact family supplies the hypothesis of the product tests. -/
theorem translatedAt_of_compact (ht : CompactTranslated D dt C)
    (u : E →L[ℝ] ℝ) (hu : u ∈ interior (dualRegion C)) : TranslatedAt D dt u := by
  let J : Set (E →L[ℝ] ℝ) := {u}
  let v : J := ⟨u, mem_singleton u⟩
  have h := ht J isCompact_singleton (singleton_subset_iff.mpr hu)
  have hp : Tendsto (fun B : ℝ => (B,v)) atTop (atTop ×ˢ (⊤ : Filter J)) :=
    tendsto_id.prodMk tendsto_top
  have ht' := translatedAlong_comp h hp
  intro φ g hφ hg hc
  exact ht' φ g hφ hg hc

end Manin
