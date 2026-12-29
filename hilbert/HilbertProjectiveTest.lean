import HilbertMatrixPacket

/-! §24. An open quotient admits compact representatives over a compact
set. Apply to the projective test after the fixed conjugation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Set
open scoped Classical Topology
variable {X Y : Type} [TopologicalSpace X] [LocallyCompactSpace X] [TopologicalSpace Y]

theorem compact_reps (p : X → Y) (ho : IsOpenMap p) (hs : Function.Surjective p)
    {C : Set Y} (hc : IsCompact C) :
    ∃ D : Set X, IsCompact D ∧ C ⊆ p '' D := by
  choose D hk hD using fun x : X => exists_compact_mem_nhds x
  obtain ⟨l,hl⟩ := hc.elim_finite_subcover (fun x => p '' interior (D x))
    (fun x => ho _ isOpen_interior) (by
      intro y _
      obtain ⟨x,rfl⟩ := hs y
      exact Set.mem_iUnion.mpr ⟨x,x,mem_interior_iff_mem_nhds.mpr (hD x),rfl⟩)
  refine ⟨⋃ x ∈ l, D x, l.finite_toSet.isCompact_biUnion (fun x _ => hk x),?_⟩
  intro y hy
  obtain ⟨x,hx,z,hz,rfl⟩ := Set.mem_iUnion₂.mp (hl hy)
  exact ⟨z,Set.mem_iUnion₂.mpr ⟨x,hx,interior_subset hz⟩,rfl⟩

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

theorem projective_test (p : X → Y) (ho : IsOpenMap p) (hs : Function.Surjective p)
    (M : X → M₂) (hm : Continuous M) (hd : ∀ x, (M x).det ≠ 0)
    (fiber : ∀ x y, p x = p y → ∃ s : K, s • M x = M y)
    (f : Y → ℂ) (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ t : FixedTest w, ∀ x, ‖f (p x)‖ ≤ t.B ∧
      (f (p x) ≠ 0 → ∃ s : K, s • M x ∈ t.C) := by
  obtain ⟨D,hD,hp⟩ := compact_reps p ho hs hc
  obtain ⟨B,hB⟩ := (show IsCompact (tsupport f) from hc).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨⟨M '' D,hD.image hm,?_,max 0 B,le_max_left _ _⟩,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact hd x
  intro x
  by_cases h : f (p x) = 0
  · exact ⟨by simp [h],fun he => (he h).elim⟩
  have hx : p x ∈ tsupport f := subset_closure h
  obtain ⟨y,hy,he⟩ := hp hx
  obtain ⟨s,hsm⟩ := fiber x y he.symm
  exact ⟨(hB _ hx).trans (le_max_right _ _),fun _ => ⟨s,y,hy,hsm.symm⟩⟩

end QuadraticTwists.Hilbert.Hecke
