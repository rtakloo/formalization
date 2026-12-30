import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Complex.Basic

/-! §6.1, Step 1. A separating family of continuous unitary
characters gives uniform approximation by trigonometric polynomials. -/
namespace Manin

variable (H : Type*) [TopologicalSpace H] [Group H]

noncomputable def phaseCharacters : Set C(H,ℂ) :=
  {f | f 1 = 1 ∧ (∀ g h, f (g*h) = f g * f h) ∧ ∀ g, ‖f g‖ = 1}

theorem phaseCharacters_one : (1 : C(H,ℂ)) ∈ phaseCharacters H := by
  simp [phaseCharacters]

variable {H}

theorem phaseCharacters_mul {f g : C(H,ℂ)} (hf : f ∈ phaseCharacters H)
    (hg : g ∈ phaseCharacters H) : f*g ∈ phaseCharacters H := by
  refine ⟨by simp [hf.1,hg.1], fun u v => ?_,fun u => ?_⟩
  · simp only [ContinuousMap.mul_apply,hf.2.1,hg.2.1]
    exact mul_mul_mul_comm _ _ _ _
  · simp [norm_mul,hf.2.2,hg.2.2]

theorem phaseCharacters_star {f : C(H,ℂ)} (hf : f ∈ phaseCharacters H) :
    star f ∈ phaseCharacters H := by
  refine ⟨by simp [hf.1], fun u v => ?_, fun u => ?_⟩
  · simp [hf.2.1, mul_comm]
  · simp [hf.2.2]

variable (H)

noncomputable def trigAlgebra : StarSubalgebra ℂ C(H,ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (phaseCharacters H)
  star_mem' := by
    show Algebra.adjoin ℂ (phaseCharacters H) ≤ star (Algebra.adjoin ℂ (phaseCharacters H))
    exact Algebra.adjoin_le fun _ h => Algebra.subset_adjoin (phaseCharacters_star h)

theorem trigAlgebra_span :
    (trigAlgebra H).toSubalgebra.toSubmodule = Submodule.span ℂ (phaseCharacters H) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Set.Subset.trans ?_ Submodule.subset_span
  intro f hf
  exact Submonoid.closure_induction (fun _ h => h) (phaseCharacters_one H)
    (fun _ _ _ _ h k => phaseCharacters_mul h k) hf

theorem dense_trig [CompactSpace H] [T2Space H]
    (hsep : ∀ g h : H, g ≠ h → ∃ f ∈ phaseCharacters H, f g ≠ f h) :
    Dense (Submodule.span ℂ (phaseCharacters H) : Set C(H,ℂ)) := by
  have hs : (trigAlgebra H).SeparatesPoints := by
    intro g h hne
    obtain ⟨f,hf,he⟩ := hsep g h hne
    exact ⟨_,⟨f, Algebra.subset_adjoin hf, rfl⟩,he⟩
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← trigAlgebra_span H]
  exact congrArg (fun B : StarSubalgebra ℂ C(H,ℂ) => B.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hs)

end Manin
