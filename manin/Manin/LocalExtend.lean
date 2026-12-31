import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! §6.2. A homeomorphism between two measurable fibers supplies
ambient measurable parametrization and coordinate maps. -/

namespace Manin

variable {D X : Type*} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {U : Set D} {V : Set X}

/-- Only the restrictions to the specified fibers are required to be continuous
and inverse to one another. -/
theorem exists_local_extension (hU : MeasurableSet U) (hV : MeasurableSet V) (hne : U.Nonempty)
    (E : ↥U ≃ₜ ↥V) :
    ∃ (c : D → X) (l : X → D), Measurable c ∧ Measurable l ∧
      ContinuousOn c U ∧ ContinuousOn l V ∧
      (∀ x : U, c x = (E x : X)) ∧ (∀ y : V, l y = (E.symm y : D)) ∧
      c '' U = V ∧ l '' V = U ∧ (∀ x ∈ U, l (c x) = x) ∧ (∀ y ∈ V, c (l y) = y) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hE : Continuous (fun x : U => (E x : X)) := continuous_subtype_val.comp E.continuous
  have hF : Continuous (fun y : V => (E.symm y : D)) :=
    continuous_subtype_val.comp E.symm.continuous
  obtain ⟨c, hc, hce⟩ := (MeasurableEmbedding.subtype_coe hU).exists_measurable_extend
    hE.measurable (fun _ => ⟨(E ⟨x₀, hx₀⟩ : X)⟩)
  obtain ⟨l, hl, hle⟩ := (MeasurableEmbedding.subtype_coe hV).exists_measurable_extend
    hF.measurable (fun _ => ⟨x₀⟩)
  have hcU : ContinuousOn c U := by
    apply continuousOn_iff_continuous_restrict.mpr
    change Continuous (c ∘ ((↑) : U → D))
    rw [hce]
    exact hE
  have hlV : ContinuousOn l V := by
    apply continuousOn_iff_continuous_restrict.mpr
    change Continuous (l ∘ ((↑) : V → X))
    rw [hle]
    exact hF
  have he (x : U) : c x = (E x : X) := congrFun hce x
  have hf (y : V) : l y = (E.symm y : D) := congrFun hle y
  have hcu (x : D) (hx : x ∈ U) : c x ∈ V := by
    rw [show c x = (E ⟨x, hx⟩ : X) from he ⟨x, hx⟩]
    exact (E ⟨x, hx⟩).property
  have hlv (y : X) (hy : y ∈ V) : l y ∈ U := by
    rw [show l y = (E.symm ⟨y, hy⟩ : D) from hf ⟨y, hy⟩]
    exact (E.symm ⟨y, hy⟩).property
  have hleft (x : D) (hx : x ∈ U) : l (c x) = x := by
    change l (c (⟨x, hx⟩ : U)) = x
    rw [he, hf, E.symm_apply_apply]
  have hright (y : X) (hy : y ∈ V) : c (l y) = y := by
    change c (l (⟨y, hy⟩ : V)) = y
    rw [hf, he, E.apply_symm_apply]
  refine ⟨c, l, hc, hl, hcU, hlV, he, hf, ?_, ?_, hleft, hright⟩
  · exact Set.Subset.antisymm (Set.image_subset_iff.mpr (fun x hx => hcu x hx))
      (fun y hy => ⟨l y, hlv y hy, hright y hy⟩)
  · exact Set.Subset.antisymm (Set.image_subset_iff.mpr (fun y hy => hlv y hy))
      (fun x hx => ⟨c x, hcu x hx, hleft x hx⟩)

end Manin
