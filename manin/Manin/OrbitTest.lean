import Manin.NilLocalTest
import Mathlib.Topology.Homeomorph.Lemmas

/-! §6. Transport a group test to the open orbit, then extend it by zero
on the complement. The product identity only uses the selected places. -/

namespace Manin

section Local

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {η : X → Y}
    (hη : Topology.IsOpenEmbedding η) {f : X → ℂ}

noncomputable def nilOrbitTest (hη : Topology.IsOpenEmbedding η) (f : X → ℂ) :
    Set.range η → ℂ :=
  f ∘ hη.isEmbedding.toHomeomorph.symm

theorem isLocallyConstant_nilOrbitTest (hf : IsLocallyConstant f) :
    IsLocallyConstant (nilOrbitTest hη f) :=
  hf.comp_continuous hη.isEmbedding.toHomeomorph.symm.continuous

theorem bounded_nilOrbitTest (hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    ∃ C : ℝ, ∀ y, ‖nilOrbitTest hη f y‖ ≤ C := by
  obtain ⟨C, hC⟩ := hb
  exact ⟨C, fun y => hC (hη.isEmbedding.toHomeomorph.symm y)⟩

theorem nilOrbitTest_apply (f : X → ℂ) (x : X) :
    nilZeroExtend (nilOrbitTest hη f) (η x) = f x := by
  rw [nilZeroExtend, dif_pos (Set.mem_range_self x)]
  exact congrArg f (hη.isEmbedding.toHomeomorph.symm_apply_apply x)

end Local

theorem nilLocalTest_orbit_apply {ι : Type*} {X Y : ι → Type*}
    [∀ v, TopologicalSpace (X v)] [∀ v, TopologicalSpace (Y v)] {η : ∀ v, X v → Y v}
    (s : Finset ι) (hη : ∀ v, Topology.IsOpenEmbedding (η v))
    (φ : (∀ v, Y v) → ℂ) (f : ∀ v, X v → ℂ) {x : ∀ v, X v} {y : ∀ v, Y v}
    (hy : ∀ v ∈ s, y v = η v (x v)) :
    nilLocalTest s φ (fun v => nilOrbitTest (hη v) (f v)) y = φ y * ∏ v ∈ s, f v (x v) := by
  unfold nilLocalTest
  refine congrArg (φ y * ·) (Finset.prod_congr rfl fun v hv => ?_)
  rw [hy v hv, nilOrbitTest_apply]

end Manin
