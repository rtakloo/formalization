import Manin.AffinePole
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Noetherian

/-! §6, Corollary 6.4. A rational function failing to extend on an affine
open of a normal locally Noetherian integral scheme fails to be regular
at a point of codimension one in that open. -/

namespace Manin

open AlgebraicGeometry

theorem mem_localization_of_stalk_image {R S K : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [Field K] [Algebra R S] [Algebra R K] [IsFractionRing R K]
    [Algebra S K] [IsScalarTower R S K] (P : Ideal R) [P.IsPrime]
    [IsLocalization.AtPrime S P] {x : K} (hx : x ∈ Set.range (algebraMap S K)) :
    x ∈ Localization.subalgebra.ofField K _ P.primeCompl_le_nonZeroDivisors := by
  obtain ⟨z,rfl⟩ := hx
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj P.primeCompl z
  have hb : algebraMap R K b.val ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (P.primeCompl_le_nonZeroDivisors b.2)
  refine ⟨a,b.val,b.2,(eq_mul_inv_iff_mul_eq₀ hb).mpr ?_⟩
  rw [IsScalarTower.algebraMap_apply R S K, ← map_mul, he,
    ← IsScalarTower.algebraMap_apply]

variable {X : Scheme} [IsIntegral X] {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    (hn : ∀ x : U, IsIntegrallyClosed (X.presheaf.stalk x))

include hU hn

theorem chart_integrallyClosed_of_stalks : IsIntegrallyClosed Γ(X,U) := by
  haveI := functionField_isFractionRing_of_isAffineOpen X U hU
  apply (isIntegrallyClosed_iff X.functionField).mpr
  intro f hf
  change f ∈ Set.range (algebraMap Γ(X,U) X.functionField)
  rw [← Algebra.mem_bot, ← MaximalSpectrum.iInf_localization_eq_bot, Algebra.mem_iInf]
  intro v
  let x : U := hU.isoSpec.inv.base ⟨v.asIdeal,v.isMaximal.isPrime⟩
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf x
  haveI := functionField_isScalarTower X U x
  haveI : IsLocalization.AtPrime (X.presheaf.stalk x) v.asIdeal :=
    hU.isLocalization_stalk' ⟨v.asIdeal,v.isMaximal.isPrime⟩ x.2
  haveI := hn x
  apply mem_localization_of_stalk_image (S := X.presheaf.stalk x) v.asIdeal
  exact IsIntegrallyClosed.algebraMap_eq_of_integral hf.tower_top

variable [IsLocallyNoetherian X] {f : X.functionField}

theorem exists_chart_pole (hf : f ∉ Set.range (algebraMap Γ(X,U) X.functionField)) :
    ∃ x : U, ringKrullDim (X.presheaf.stalk x) = 1 ∧
      f ∉ Set.range (algebraMap (X.presheaf.stalk x) X.functionField) := by
  haveI := functionField_isFractionRing_of_isAffineOpen X U hU
  haveI : IsNoetherianRing Γ(X,U) := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  haveI := chart_integrallyClosed_of_stalks hU hn
  obtain ⟨P,hP,hht,hpole⟩ := exists_affine_pole hf
  let x : U := hU.isoSpec.inv.base ⟨P,hP⟩
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf x
  haveI := functionField_isScalarTower X U x
  haveI : IsLocalization.AtPrime (X.presheaf.stalk x) P :=
    hU.isLocalization_stalk' ⟨P,hP⟩ x.2
  refine ⟨x,?_,fun h => hpole (mem_localization_of_stalk_image P h)⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P, hht]
  rfl

theorem exists_chart_boundary_pole {O : Set X}
    (hf : f ∉ Set.range (algebraMap Γ(X,U) X.functionField))
    (hreg : ∀ x ∈ O, f ∈ Set.range (algebraMap (X.presheaf.stalk x) X.functionField)) :
    ∃ x : X, x ∈ U ∧ x ∉ O ∧ ringKrullDim (X.presheaf.stalk x) = 1 ∧
      f ∉ Set.range (algebraMap (X.presheaf.stalk x) X.functionField) := by
  obtain ⟨x,hx,hpole⟩ := exists_chart_pole hU hn hf
  exact ⟨x,x.2,fun h => hpole (hreg x h),hx,hpole⟩

theorem exists_chart_pole_of_regular_on_open {O : X.Opens} [Nonempty O]
    (hf : f ∉ Set.range (algebraMap Γ(X,U) X.functionField))
    (hreg : f ∈ Set.range (algebraMap Γ(X,O) X.functionField)) :
    ∃ x : X, x ∈ U ∧ x ∉ O ∧ IsNoetherianRing (X.presheaf.stalk x) ∧
      ringKrullDim (X.presheaf.stalk x) = 1 ∧
      f ∉ Set.range (algebraMap (X.presheaf.stalk x) X.functionField) := by
  obtain ⟨x,hx,hpole⟩ := exists_chart_pole hU hn hf
  refine ⟨x,x.2,?_,?_,hx,hpole⟩
  · intro hxO
    obtain ⟨s,hs⟩ := hreg
    let y : O := ⟨x,hxO⟩
    letI := TopCat.Presheaf.algebra_section_stalk X.presheaf y
    haveI := functionField_isScalarTower X O y
    apply hpole
    exact ⟨algebraMap Γ(X,O) (X.presheaf.stalk y) s,
      (IsScalarTower.algebraMap_apply Γ(X,O) (X.presheaf.stalk y) X.functionField s).symm.trans hs⟩
  · letI := TopCat.Presheaf.algebra_section_stalk X.presheaf x
    haveI := hU.isLocalization_stalk x
    exact IsLocalization.isNoetherianRing (hU.primeIdealOf x).asIdeal.primeCompl _
      (IsLocallyNoetherian.component_noetherian ⟨U,hU⟩)

end Manin
