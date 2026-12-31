import Manin.RelativePartition
import Manin.SliceTubeAction

/-! Proposition 9.2. The translated average on the entire unipotent slice
is independent of the point with a given clopen label. -/

namespace Manin
open MeasureTheory ProbabilityTheory Set
open scoped Classical

variable {X Z ι Y G A₀ : Type*} [Group A₀] [TopologicalSpace A₀]
    [IsTopologicalGroup A₀] [T1Space A₀] [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {π : Measure X} [IsProbabilityMeasure π]
    {R : Z → X → X} {χ : Z → ℂ} {L : ι → Set (X → X)} {bad : Finset ι}
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [Group G] [MeasurableSpace G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [BorelSpace G] [MeasurableMul G]
    {μ : Measure G} [μ.IsHaarMeasure] {T : G → C(X,X)} {U : Set (A₀ × G)}
    {η : A₀ × G → Y} {ρ : ℝ} {v : ι}

theorem exists_relative_operator (A : G →* (Lp ℂ 2 π ≃ₗᵢ[ℂ] Lp ℂ 2 π))
    (hc : IsCompact U) (ho : IsOpen U) (hi : Function.Injective η)
    (he : IsOpenMap η) (hη : Continuous η) (hv : v ∉ bad) (hρ : 0 ≤ ρ)
    (hT : Continuous (fun p : G × X => T p.1 p.2))
    (hr : ∀ t f, A t (ContinuousMap.toLp 2 π ℂ f) = ContinuousMap.toLp 2 π ℂ (f.comp (T t)))
    (hphase : ∀ t z x, ∃ z', χ z' = χ z ∧ T t (R z x) = R z' (T t x))
    (hcomm : ∀ i ∉ bad, i ≠ v → ∀ F ∈ L i, ∀ t x, T t (F x) = F (T t x))
    (hsq : ∀ a : A₀, {g | (a,g) ∈ U}.Nonempty → ∀ f : C(X,ℂ), (∀ z x, f (R z x) = χ z * f x) → sliceLevel L v f →
      ‖∫ t, A t (ContinuousMap.toLp 2 π ℂ f) ∂cond μ {t | (a,t) ∈ U}‖ ^ 2 ≤
        ‖ContinuousMap.toLp 2 π ℂ f‖ ^ 2 * ρ ^ 2) :
    ∃ B : Y → Lp ℂ 2 π → Lp ℂ 2 π,
      IsLocallyConstant B ∧ (∀ y ∉ η '' U, B y = id) ∧
      (∀ a g, (a,g) ∈ U → ∀ w, B (η (a,g)) w = A g⁻¹ (∫ t, A t w ∂cond μ {t | (a,t) ∈ U})) ∧
      ∀ S : Finset ι, v ∉ S → ∀ w, admissible π R χ (sliceLevel L) bad S w → ∀ y,
        admissible π R χ (sliceLevel L) bad (insert v S) (B y w) ∧
        (y ∈ η '' U → ‖B y w‖ ≤ ρ * ‖w‖) ∧ (y ∉ η '' U → ‖B y w‖ ≤ ‖w‖) := by
  obtain ⟨label,_,hl,hΩ,hsame⟩ := exists_relative_tube_labels hc ho hi he hη
  let S := fun a : A₀ => {g | (a,g) ∈ U}
  let e := fun (a : A₀) (g : G) => η (a,g)
  have hmem (a : A₀) (g : G) : g ∈ S a ↔ e a g ∈ η '' U :=
    ⟨mem_image_of_mem η,fun ⟨_,hx,h⟩ => show (a,g) ∈ U from hi h ▸ hx⟩
  obtain ⟨B,hB,hout,hform,hex,_⟩ := exists_slice_operators μ A (η '' U)
    S e label hl hΩ hmem hsame
  refine ⟨B,hB,hout,fun a g hg => hform _ ((hmem a g).mp hg) a g rfl,?_⟩
  refine slice_action_step μ A v (P := admissible π R χ (sliceLevel L) bad)
    (π := e) (S := S) (label := label) hρ hout hform hex
    (fun _ _ _ hw => admissible_insert v hw) (fun _ => admissible_level_zero) ?_ ?_
  · intro J _ w hw a g hg
    obtain ⟨hca,hoa⟩ := relative_slice_compact_open hc ho a
    letI := slice_probability_of_compact_open μ hca hoa ⟨g,hg⟩
    exact admissible_slice_average A hT hr μ (S a) g hw hphase hcomm
  · intro J hv' w hw a hne
    obtain ⟨f,rfl,hf,hvfix⟩ := admissible_level hw hv hv'
    exact hsq a hne f hf hvfix

end Manin
