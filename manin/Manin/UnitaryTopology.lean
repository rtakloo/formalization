import Manin.UnitaryFiniteTopology
import Manin.UnitaryArchTopology
import Manin.UnitaryTate
import Mathlib.Topology.Algebra.Group.Quotient

/-! A06. The positive module and the given characters on the same
topological idèle class group. -/

namespace Manin
open NumberField
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

abbrev UnitaryClassGroup (K : Type) [Field K] [NumberField K] :=
  NarrowIdele K ⧸ (narrowDiagonal K).range

theorem unitaryNorm_continuous (K : Type) [Field K] [NumberField K] :
    Continuous (unitaryNorm (K := K)) :=
  (unitaryArchNorm_continuous K).mul (unitaryFiniteNorm_continuous K)

noncomputable def unitaryNormHom (K : Type) [Field K] [NumberField K] :
    NarrowIdele K →* ℝ where
  toFun := unitaryNorm
  map_one' := by simpa only [map_one] using unitaryNorm_principal (1 : Kˣ)
  map_mul' := unitaryNorm_mul

noncomputable def unitaryClassNorm (K : Type) [Field K] [NumberField K] :
    UnitaryClassGroup K →* ℝ :=
  QuotientGroup.lift _ (unitaryNormHom K) (by
    rintro _ ⟨a, rfl⟩
    exact unitaryNorm_principal a)

theorem unitaryClassNorm_mk (x : NarrowIdele K) :
    unitaryClassNorm K (QuotientGroup.mk x) = unitaryNorm x := rfl

theorem unitaryClassNorm_pos (x : UnitaryClassGroup K) : 0 < unitaryClassNorm K x := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  exact unitaryNorm_pos y

theorem unitaryClassNorm_continuous (K : Type) [Field K] [NumberField K] :
    Continuous (unitaryClassNorm K) := by
  apply QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp
  exact unitaryNorm_continuous K

theorem unitaryClass_character {q : (Ideal (𝓞 K))⁰} {χ : NarrowIdele K →* ℂ}
    (h : UnitaryCharacter q χ) :
    ∃ ψ : UnitaryClassGroup K →* ℂ, Continuous ψ ∧ ψ ≠ 1 ∧
      (∀ z, ‖ψ z‖ = 1) ∧ ∀ x, ψ (QuotientGroup.mk x) = χ x := by
  obtain ⟨hc, hn, hd, _, _, hne⟩ := h
  have hk : (narrowDiagonal K).range ≤ χ.ker := by
    rintro _ ⟨a, rfl⟩
    exact hd a
  let ψ := QuotientGroup.lift _ χ hk
  have he (x : NarrowIdele K) : ψ (QuotientGroup.mk x) = χ x := rfl
  refine ⟨ψ, QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp hc, ?_, ?_, he⟩
  · intro H
    apply hne
    ext x
    rw [← he, H]
    rfl
  · intro z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    exact hn x

end Manin
