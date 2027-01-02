import Manin.TranslationRanges
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! A finite generating family makes the deep cone filter countably generated.  This is the
sequentiality input needed when a sequence theorem is applied to the §15 deep-filter limit. -/

namespace Manin

open Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}

theorem deepFilter_eq_generators {G : Finset E}
    (hG : ∀ g ∈ G, g ∈ C ∧ g ≠ 0)
    (hgen : ∀ y ∈ C, ∃ c : E → ℝ, (∀ g ∈ G, 0 ≤ c g) ∧ y = ∑ g ∈ G, c g • g) :
    deepFilter C = ⨅ g ∈ G, comap (fun t : E →L[ℝ] ℝ => t g) atTop := by
  apply le_antisymm
  · have h : Tendsto id (deepFilter C)
        (⨅ g ∈ G, comap (fun t : E →L[ℝ] ℝ => t g) atTop) := by
      rw [tendsto_iInf]
      intro g
      rw [tendsto_iInf]
      intro hg
      rw [tendsto_comap_iff]
      simpa only [Function.comp_def, id_eq] using
        (tendsto_deepFilter_iff.mp tendsto_id) g (hG g hg).1 (hG g hg).2
    simpa only [map_id] using h
  · have h : Tendsto id (⨅ g ∈ G, comap (fun t : E →L[ℝ] ℝ => t g) atTop)
        (deepFilter C) := by
      apply (tendsto_deepFilter_iff_generators hG hgen).2
      intro g hg
      have hf : Tendsto id (⨅ g ∈ G, comap (fun t : E →L[ℝ] ℝ => t g) atTop)
          (comap (fun t : E →L[ℝ] ℝ => t g) atTop) := by
        show (⨅ g ∈ G, comap (fun t : E →L[ℝ] ℝ => t g) atTop) ≤
          comap (fun t : E →L[ℝ] ℝ => t g) atTop
        exact iInf_le_of_le g (iInf_le (fun _ : g ∈ G =>
          comap (fun t : E →L[ℝ] ℝ => t g) atTop) hg)
      simpa only [Function.comp_def, id_eq] using (tendsto_comap_iff.mp hf)
    simpa only [map_id] using h

theorem deepFilter_isCountablyGenerated {G : Finset E}
    (hG : ∀ g ∈ G, g ∈ C ∧ g ≠ 0)
    (hgen : ∀ y ∈ C, ∃ c : E → ℝ, (∀ g ∈ G, 0 ≤ c g) ∧ y = ∑ g ∈ G, c g • g) :
    (deepFilter C).IsCountablyGenerated := by
  rw [deepFilter_eq_generators hG hgen]
  rw [iInf_subtype']
  infer_instance

end Manin
