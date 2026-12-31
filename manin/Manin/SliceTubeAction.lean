import Manin.SliceAdmissible
import Manin.SliceTubeLabels
import Manin.SliceLabels
import Manin.SliceAction

/-! Corollary 6.4. Construct all the operators at one place using
the compact open tube and the single unshifted squared estimate. -/
namespace Manin
open MeasureTheory ProbabilityTheory Set
open scoped Classical

variable {X Z ι Y G : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {π : Measure X} [IsProbabilityMeasure π]
    {R : Z → X → X} {χ : Z → ℂ} {L : ι → Set (X → X)} {bad : Finset ι}
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [Group G] [MeasurableSpace G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [BorelSpace G] [MeasurableMul G]
    {μ : Measure G} [μ.IsHaarMeasure] {T : G → C(X,X)} {U : Set G}
    {η : G → Y} {ρ : ℝ} {v : ι}

theorem exists_tube_operator (A : G →* (Lp ℂ 2 π ≃ₗᵢ[ℂ] Lp ℂ 2 π))
    (hc : IsCompact U) (ho : IsOpen U) (hi : Function.Injective η)
    (he : IsOpenMap η) (hη : Continuous η) (hv : v ∉ bad) (hρ : 0 ≤ ρ)
    (hT : Continuous (fun p : G × X => T p.1 p.2))
    (hr : ∀ t f, A t (ContinuousMap.toLp 2 π ℂ f) = ContinuousMap.toLp 2 π ℂ (f.comp (T t)))
    (hphase : ∀ t z x, ∃ z', χ z' = χ z ∧ T t (R z x) = R z' (T t x))
    (hcomm : ∀ i ∉ bad, i ≠ v → ∀ F ∈ L i, ∀ t x, T t (F x) = F (T t x))
    (hsq : U.Nonempty → ∀ f : C(X,ℂ), (∀ z x, f (R z x) = χ z * f x) → sliceLevel L v f →
      ‖∫ t, A t (ContinuousMap.toLp 2 π ℂ f) ∂cond μ U‖ ^ 2 ≤
        ‖ContinuousMap.toLp 2 π ℂ f‖ ^ 2 * ρ ^ 2) :
    ∃ B : Y → Lp ℂ 2 π → Lp ℂ 2 π,
      IsLocallyConstant B ∧ (∀ y ∉ η '' U, B y = id) ∧
      (∀ g ∈ U, ∀ w, B (η g) w = A g⁻¹ (∫ t, A t w ∂cond μ U)) ∧
      ∀ S : Finset ι, v ∉ S → ∀ w, admissible π R χ (sliceLevel L) bad S w → ∀ y,
        admissible π R χ (sliceLevel L) bad (insert v S) (B y w) ∧
        (y ∈ η '' U → ‖B y w‖ ≤ ρ * ‖w‖) ∧ (y ∉ η '' U → ‖B y w‖ ≤ ‖w‖) := by
  obtain ⟨label,_,hl,hΩ,hsame⟩ := exists_tube_labels hc ho hi he hη
  have hmem (_ : Unit) (g : G) : g ∈ U ↔ η g ∈ η '' U :=
    ⟨mem_image_of_mem η,fun ⟨_,hx,h⟩ => hi h ▸ hx⟩
  obtain ⟨B,hB,hout,hform,hex,_⟩ := exists_slice_operators μ A (η '' U)
    (fun _ : Unit => U) (fun _ => η) label hl hΩ hmem
    (fun _ g _ k => hsame g k)
  refine ⟨B,hB,hout,fun g hg => hform _ ((hmem () g).mp hg) () g rfl,?_⟩
  refine slice_action_step μ A v (P := admissible π R χ (sliceLevel L) bad)
    (π := fun _ : Unit => η) (S := fun _ => U) (label := label) hρ hout hform hex
    (fun _ _ _ hw => admissible_insert v hw) (fun _ => admissible_level_zero) ?_ ?_
  · intro S _ w hw _ g hg
    letI := slice_probability_of_compact_open μ hc ho ⟨g,hg⟩
    exact admissible_slice_average A hT hr μ U g hw hphase hcomm
  · intro S hv' w hw _ hne
    obtain ⟨f,rfl,hf,hvfix⟩ := admissible_level hw hv hv'
    exact hsq hne f hf hvfix

end Manin
