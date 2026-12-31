import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Corollary 6.4. Regularity in the function field is local. On an
integral scheme, equal generic germs make local sections compatible. -/

namespace Manin
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u
variable {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] {z : X.functionField}

/-- Nonempty open sets suffice for the gluing. -/
theorem functionField_global_of_cover {ι : Type*} [Nonempty ι] (U : ι → X.Opens)
    [hU : ∀ i, Nonempty (U i)] (hcov : ⊤ ≤ iSup U)
    (h : ∀ i, ∃ s : Γ(X, U i), X.germToFunctionField (U i) s = z) :
    ∃ t : Γ(X, ⊤), X.presheaf.Γgerm (genericPoint X) t = z := by
  choose s hs using h
  have hg (i : ι) : genericPoint X ∈ U i :=
    ((genericPoint_spec X).mem_open_set_iff (U i).isOpen).mpr (by simpa using hU i)
  have hc : X.presheaf.IsCompatible U s := by
    intro i j
    apply germ_injective_of_isIntegral X (U := U i ⊓ U j) (genericPoint X) ⟨hg i, hg j⟩
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
    exact (hs i).trans (hs j).symm
  obtain ⟨t, ht, _⟩ := X.sheaf.existsUnique_gluing' U ⊤ (fun i => homOfLE le_top) hcov s hc
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨t, ?_⟩
  rw [← X.presheaf.Γgerm_res_apply (i := homOfLE le_top) (genericPoint X) (hg i) t]
  exact (congrArg (X.germToFunctionField (U i)) (ht i)).trans (hs i)

theorem functionField_global_of_affine
    (h : ∀ U : X.Opens, IsAffineOpen U → ∀ [Nonempty U],
      ∃ s : Γ(X, U), X.germToFunctionField U s = z) :
    ∃ t : Γ(X, ⊤), X.presheaf.Γgerm (genericPoint X) t = z := by
  have ha (x : X) : ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U := by
    obtain ⟨U, hU, hx, _⟩ := Opens.isBasis_iff_nbhd.mp (isBasis_affine_open X)
      (show x ∈ (⊤ : X.Opens) from trivial)
    exact ⟨U, hU, hx⟩
  choose U hU hx using ha
  letI : ∀ x, Nonempty (U x) := fun x => ⟨⟨x, hx x⟩⟩
  exact functionField_global_of_cover U (fun x _ => Opens.mem_iSup.mpr ⟨x, hx x⟩)
    (fun x => h (U x) (hU x))

theorem exists_bad_affine_chart
    (h : ¬ ∃ t : Γ(X, ⊤), X.presheaf.Γgerm (genericPoint X) t = z) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : Nonempty U),
      ¬ ∃ s : Γ(X, U), X.germToFunctionField U s = z := by
  by_contra hn
  apply h
  apply functionField_global_of_affine
  intro U hU hne
  exact Classical.byContradiction (fun he => hn ⟨U, hU, hne, he⟩)

/-- For a section on the orbit, failure to extend produces a chart on
which the corresponding rational function is not in the coordinate ring. -/
theorem bad_affine_chart_of_no_extension {V : X.Opens} [Nonempty V] {s : Γ(X, V)}
    (h : ¬ ∃ t : Γ(X, ⊤), X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t = s) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : Nonempty U),
      ¬ ∃ a : Γ(X, U), X.germToFunctionField U a = X.germToFunctionField V s := by
  apply exists_bad_affine_chart
  rintro ⟨t, ht⟩
  apply h
  refine ⟨t, X.germToFunctionField_injective V ?_⟩
  exact (X.presheaf.Γgerm_res_apply (i := homOfLE (le_top : V ≤ ⊤)) (genericPoint X)
    (((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr
      (by simpa using (inferInstance : Nonempty V))) t).trans ht

end Manin
