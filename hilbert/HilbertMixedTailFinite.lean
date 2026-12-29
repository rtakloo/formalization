import HilbertMixedTailIndicator
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))

variable {S : Set (Ideal (𝓞 F))} {K : ℝ} (r : Places S K → ℕ)

theorem mixed_tail_finite (hc : ∀ w ∉ E, BallConductor (F:=F) w (τ w) 0)
    (δ : Option F) :
    ∃ T : Finset P, E ⊆ T ∧ ∀ w ∉ T,
      mixedTestAt E τ L r w (δ.map (FinitePlace.embedding w.maximalIdeal)) =
        (mixedBox w).indicator (fun _ => (1:ℂ)) := by
  let U := E ∪ (univ : Finset (Places S K)).image goodPlace
  let a := δ.getD 0
  have ha : ∃ V : Finset P, ∀ w ∉ V, a ≠ 0 → w a = 1 := by
    by_cases h : a = 0
    · exact ⟨∅,fun _ _ h' => (h' h).elim⟩
    refine ⟨(FinitePlace.mulSupport_finite h).toFinset,fun w hw _ => ?_⟩
    by_contra hn
    exact hw ((FinitePlace.mulSupport_finite h).mem_toFinset.mpr hn)
  obtain ⟨V,hV⟩ := ha
  refine ⟨U ∪ V,fun w hw => mem_union_left _ (mem_union_left _ hw),?_⟩
  intro w hw
  have he : w ∉ E := fun h => hw (mem_union_left _ (mem_union_left _ h))
  have hi : ¬ ∃ j : Places S K, goodPlace j = w := by
    rintro ⟨j,hj⟩
    exact hw (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,hj⟩)))
  have hd : ∀ t, δ.map (FinitePlace.embedding w.maximalIdeal) = some t → t ≠ 0 → ‖t‖ = 1 := by
    intro t ht hn
    have h : FinitePlace.embedding w.maximalIdeal a = t := by
      unfold a
      cases δ with
      | none => cases ht
      | some x => exact Option.some.inj ht
    have hz : a ≠ 0 := fun ha => hn (by rw [← h,ha,map_zero])
    rw [← h,FinitePlace.norm_embedding_eq]
    exact hV w (fun hv => hw (mem_union_right _ hv)) hz
  rw [← mixed_tail_indicator w (τ w) (hc w he) _ hd]
  funext p
  rw [mixed_test_at_good E τ L r w he,finiteTest,if_neg he,dif_neg hi]

end QuadraticTwists.Hilbert.Hecke
