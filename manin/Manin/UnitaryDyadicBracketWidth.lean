import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Provisional A205, §29 (v1 lines 6867–6871).

Perfectness says that the brackets span the Lie algebra.  Finite dimension
selects at most `finrank F V` of those brackets as generators; linearity in
the first argument absorbs each scalar coefficient into a single bracket.
-/

namespace Manin

open Finset

/-- Perfectness in the precise form used by the bounded bracket argument. -/
def UnitaryLiePerfect (F V : Type*) [Field F] [LieRing V] [LieAlgebra F V] : Prop :=
  Submodule.span F (Set.range (fun p : V × V => ⁅p.1, p.2⁆)) = ⊤

/-- A finite list of unscaled brackets representing `z`. -/
def UnitaryBracketWord {V : Type*} [LieRing V] (B : ℕ) (z : V) : Prop :=
  ∃ l : List (V × V), l.length ≤ B ∧ (l.map fun p => ⁅p.1, p.2⁆).sum = z

/-- Every element of a finite-dimensional perfect Lie algebra is a sum of
at most its dimension many brackets. -/
theorem unitary_perfect_bracket_width
    {F V : Type*} [Field F] [LieRing V] [LieAlgebra F V]
    [Module.Finite F V] (hperfect : UnitaryLiePerfect F V) (z : V) :
    UnitaryBracketWord (Module.finrank F V) z := by
  classical
  let s : Set V := Set.range (fun p : V × V => ⁅p.1, p.2⁆)
  have hs : Submodule.span F s = ⊤ := hperfect
  have hdim : Module.finrank F (Submodule.span F s) = Module.finrank F V := by
    rw [hs, finrank_top]
  obtain ⟨f, hf, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq F s
  have hz : z ∈ Submodule.span F (Set.range f) := by
    rw [hspan, hs]
    trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hz
  have hbkt (i : Fin (Module.finrank F (Submodule.span F s))) :
      ∃ p : V × V, ⁅p.1, p.2⁆ = f i := hf i
  let p : Fin (Module.finrank F (Submodule.span F s)) → V × V := fun i =>
    let witness := Classical.choose (hbkt i)
    (c i • witness.1, witness.2)
  have hp (i : Fin (Module.finrank F (Submodule.span F s))) :
      ⁅(p i).1, (p i).2⁆ = c i • f i := by
    have hw := Classical.choose_spec (hbkt i)
    simp only [p, smul_lie, hw]
  refine ⟨List.ofFn p, by simpa only [List.length_ofFn, hdim] using le_refl _, ?_⟩
  simp only [List.map_ofFn, Function.comp_def, List.sum_ofFn]
  simp_rw [hp]
  exact hc

end Manin
