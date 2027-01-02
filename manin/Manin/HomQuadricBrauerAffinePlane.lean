import Manin.HomQuadricActualBrauer
import Manin.HomQuadricTamagawaMass
import Mathlib.FieldTheory.Perfect

/-!
# The affine plane input for the split Brauer calculation

The two external inputs below are the sufficiency direction of DeMeyer,
Theorem 8, and the two-variable case of his Theorem 6. The application
is literature-relative. All maps on classes are the Azumaya base change
of HomQuadricActualBrauer.
-/

namespace Manin
noncomputable section
open Polynomial NumberField
universe u

/-- F. R. DeMeyer, Pacific J. Math. 59 (1975), Theorem 8, p. 396.
Use the vanishing of B'(R[x]), the kernel of evaluation at zero, when
the ring is von Neumann regular and its residue fields are perfect. -/
def HomQapDeMeyerEight : Prop :=
  ∀ (R : Type u) [CommRing R], (∀ x : R, ∃ y : R, x * y * x = x) →
    (∀ (I : Ideal R) [I.IsMaximal], letI := Ideal.Quotient.field I;
                                   PerfectField (R ⧸ I)) →
    ∀ b : HomQabBr R[X], homQabMap (evalRingHom 0) b = 0 → b = 0

/-- DeMeyer, Theorem 6, p. 395, with two indeterminates. The target is
the full rational function field. The source coefficient ring can be
any domain with an algebraic number field as fraction field. -/
def HomQapDeMeyerSix : Prop :=
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [Field K] [NumberField K]
    [Algebra R K] [IsFractionRing R K],
    Function.Injective (homQabMap (algebraMap R[X][X] (FractionRing R[X][X])))

section Line
variable (k : Type u) [Field k] [CharZero k]

omit [CharZero k] in
theorem hom_qap_regular : ∀ x : k, ∃ y : k, x * y * x = x := by
  intro x
  exact ⟨x⁻¹, by by_cases h : x = 0 <;> simp [h]⟩

theorem hom_qap_perfect (I : Ideal k) [I.IsMaximal] :
    letI := Ideal.Quotient.field I
    PerfectField (k ⧸ I) := by
  letI := Ideal.Quotient.field I
  letI : CharZero (k ⧸ I) := charZero_of_injective_algebraMap (algebraMap k (k ⧸ I)).injective
  infer_instance

theorem hom_qap_line (h : HomQapDeMeyerEight.{u}) : HomQabLine k := by
  intro b
  let e := evalRingHom (0 : k)
  refine ⟨homQabMap e b, sub_eq_zero.mp (h k (hom_qap_regular k) (hom_qap_perfect k) _ ?_)⟩
  have he : e.comp C = RingHom.id k := by ext; simp [e]
  change homQabMap e _ = 0
  rw [map_sub, ← hom_qab_map_comp, he, hom_qab_map_id]
  exact sub_self _

end Line

section Plane
variable (F : Type u) [Field F]

/-- Extend the coefficient embedding F[s] → F(s,q) and evaluate q at
the second indeterminate. This factors the map in Theorem 6. -/
theorem hom_qap_factor :
    ∃ g : (FractionRing F[X])[X] →+* FractionRing F[X][X],
      g.comp (mapRingHom (algebraMap F[X] (FractionRing F[X]))) =
        algebraMap F[X][X] (FractionRing F[X][X]) := by
  let j := algebraMap F[X][X] (FractionRing F[X][X])
  have hj : Function.Injective j := IsFractionRing.injective _ _
  have hi : Function.Injective (j.comp (C : F[X] →+* F[X][X])) := hj.comp C_injective
  let f : FractionRing F[X] →+* FractionRing F[X][X] := IsFractionRing.lift hi
  refine ⟨eval₂RingHom f (j X), ringHom_ext (fun a => ?_) ?_⟩
  · simp only [RingHom.comp_apply, coe_mapRingHom, map_C, coe_eval₂RingHom, eval₂_C]
    exact IsFractionRing.lift_algebraMap hi a
  · simp only [RingHom.comp_apply, coe_mapRingHom, map_X, coe_eval₂RingHom, eval₂_X]
    rfl

variable [NumberField F]

theorem hom_qap_generic (h : HomQapDeMeyerSix.{u}) : HomQabGeneric F := by
  obtain ⟨g, hg⟩ := hom_qap_factor F
  intro b c he
  apply h F F
  rw [← hg, hom_qab_map_comp, hom_qab_map_comp, he]

theorem hom_qap_inputs (h8 : HomQapDeMeyerEight.{u}) (h6 : HomQapDeMeyerSix.{u}) :
    HomQabLine F ∧ HomQabLine (FractionRing F[X]) ∧ HomQabGeneric F :=
  ⟨hom_qap_line F h8, hom_qap_line (FractionRing F[X]) h8, hom_qap_generic F h6⟩

theorem hom_qap_plane (h8 : HomQapDeMeyerEight.{u}) (h6 : HomQapDeMeyerSix.{u}) :
    Function.Bijective (homQabMap (homQabConst F)) := by
  obtain ⟨h₁, h₂, h₃⟩ := hom_qap_inputs F h8 h6
  refine ⟨?_, hom_qab_plane_constant h₁ h₂ h₃⟩
  let e := (evalRingHom (0 : F)).comp (evalRingHom (0 : F[X]))
  have he : e.comp (homQabConst F) = RingHom.id F := by ext; simp [e, homQabConst]
  intro a b hab
  have h := congrArg (homQabMap e) hab
  rw [← hom_qab_map_comp, ← hom_qab_map_comp, he, hom_qab_map_id] at h
  exact h

theorem hom_qap_constant (h8 : HomQapDeMeyerEight.{u}) (h6 : HomQapDeMeyerSix.{u})
    (b : HomQabBr (HomQabRing F)) :
    b = homQabMap (algebraMap F _) (homQabMap (homQabOrigin F) b) :=
  hom_qab_constant (hom_qap_plane F h8 h6).2 b

end Plane

open MeasureTheory
open scoped ENNReal NNReal
attribute [local instance] hom_qbo_completion_char

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1500000 in
/-- Use the actual measure of the fundamental domain from #82 in #83.
No choice of canonical local invariant characters is asserted here. -/
theorem hom_qap_split_brauer (F : Type u) [Field F] [NumberField F]
    [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)]
    (h8 : HomQapDeMeyerEight.{u}) (h6 : HomQapDeMeyerSix.{u})
    (χ : ∀ v, AddChar (HomQabBr (HomOhcCompletion F v)) ℂ)
    {ρ : ℝ≥0} (hρ : HomQhnResidue F ρ)
    {θ : Measure (homQhnIdeles (HomOhcCompletion F))}
    (hθ : HomQhnTorusHaar F ρ θ) {d : ℝ → homQhnIdeles (HomOhcCompletion F)} (hd : Measurable d)
    (hLd : ∀ a, homQhnLog (HomOhcCompletion F) (d a) = Multiplicative.ofAdd a)
    (hda : ∀ a b, d (a + b) = d a * d b) {D : Set (homQhnLog (HomOhcCompletion F)).ker}
    (hD : IsFundamentalDomain (homQtmRational F) D
      (homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd θ)) :
    let τ : HomQboOrbits F → ℝ :=
      fun _ => (homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd θ D).toReal
    HomQboComparison (homOhcNumberField F) (homQabEval (homOhcNumberField F) χ) ∧
    Subsingleton (HomQabQuotient F) ∧ ∀ y, HasSum (homQboTerm (homOhcNumberField F) τ y)
      (∑ᶠ b, homQabEval (homOhcNumberField F) χ b y) ∧
      (∑ᶠ b, homQabEval (homOhcNumberField F) χ b y) = 1 := by
  intro τ
  obtain ⟨h₁, h₂, h₃⟩ := hom_qap_inputs F h8 h6
  have hτ : τ (homQboIndex (homOhcBase F).pt) = 1 := by
    exact congrArg ENNReal.toReal (hom_qtm_mass_one F hρ hθ hd hLd hda hD) |>.trans ENNReal.toReal_one
  obtain ⟨hc, hs, he⟩ := hom_qab_number_field F h₁ h₂ h₃ χ hτ
  refine ⟨hc, hs, fun y => ⟨he y, ?_⟩⟩
  obtain ⟨ht, ht'⟩ := hom_qtm_orbit_identity F hρ hθ hd hLd hda hD y
  exact ((he y).unique ht).trans ht'

end
end Manin
