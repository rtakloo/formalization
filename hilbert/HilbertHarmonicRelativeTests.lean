import HilbertHarmonicWhittakerPair
import HilbertHarmonicFullDilation
import HilbertHarmonicFellTwist
import HilbertHarmonicWeakContainment

/-! §23, lines 5199–5206 and 5317–5332. Local tests and positive mass
for the joint conductor and sign conditions on a separated exhaustive
tempered dual. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 90000
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (A : MixedFamily w L)

/-- The unramified parameter is used only at conductor exponent zero. -/
def harmonicNormalizedFamily : MixedFamily w L where
  label := A.label
  x := fun σ => if (A.label σ).1 = 0 then A.x σ else 0
  unram := A.unram
  family := {
    table := A.family.table
    span := A.family.span
    compatible := A.family.compatible
    fricke := A.family.fricke
    a := A.family.a
    ne := A.family.ne
    common := A.family.common
    levels := A.family.levels
    member := A.family.member
    opn := A.family.opn
    compact := A.family.compact
    positive := A.family.positive
    finite := A.family.finite
    dim := A.family.dim
    satake := by
      intro σ h
      rw [if_pos h]
      exact A.family.satake σ h
    special := A.family.special }

variable (χ : (fieldAt w)ˣ →* ℂ) (sq : ∀ x, χ x ^ 2 = 1)
    (sep : ∀ σ π, ∀ U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π,
      (∀ g v, L.D.ρ π g (U v) = U (L.D.ρ σ g v)) → σ = π)

include sep in
theorem harmonic_twist_separated (σ π τ : L.D.Ω)
    (U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π) (V : L.D.X σ ≃ₗᵢ[ℂ] L.D.X τ)
    (hU : ∀ g v, L.D.ρ π (originalEquiv w L g) (U v) =
      harmonicLocalDet χ sq g • U (L.D.ρ σ (originalEquiv w L g) v))
    (hV : ∀ g v, L.D.ρ τ (originalEquiv w L g) (V v) =
      harmonicLocalDet χ sq g • V (L.D.ρ σ (originalEquiv w L g) v)) : π = τ := by
  apply sep π τ (U.symm.trans V)
  intro g z
  obtain ⟨g,rfl⟩ := (originalEquiv w L).surjective g
  obtain ⟨z,rfl⟩ := U.surjective z
  rw [LinearIsometryEquiv.trans_apply,U.symm_apply_apply,hV,hU,map_smul,
    LinearIsometryEquiv.trans_apply,U.symm_apply_apply]

include sep in

/-- Relative local test lemma. The bound of Booker–Lee–Strömbergsson,
Lemma 1.4 (1.1), is stated for any pair related by the determinant
character. The twist permutation and comparison operators are produced
from the tempered dual. -/
theorem harmonic_relative_tests
    (hc : Continuous χ)
    (exh : harmonicExhaustiveTemperedDual w L)
    (fell : ∀ σ, harmonicFell L.D σ)
    (irr : ∀ σ, harmonicHilbertIrred L.D σ)
    (r : ℕ)
    (bls : ∀ σ π, ∀ U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π,
      (∀ g z, L.D.ρ π (originalEquiv w L g) (U z) =
        harmonicLocalDet χ sq g • U (L.D.ρ σ (originalEquiv w L g) z)) →
      (A.label π).1 ≤ max (A.label σ).1 (2*r)) :
    ∃ (t : L.D.Ω → L.D.Ω) (V : ∀ σ, L.D.X σ ≃ₗᵢ[ℂ] L.D.X (t σ)),
      Function.Involutive t ∧
      (∀ σ g z, L.D.ρ (t σ) (originalEquiv w L g) (V σ z) =
        harmonicLocalDet χ sq g • V σ (L.D.ρ σ (originalEquiv w L g) z)) ∧
      (∀ σ π, ∀ U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π,
        (∀ g z, L.D.ρ π (originalEquiv w L g) (U z) =
          harmonicLocalDet χ sq g • U (L.D.ρ σ (originalEquiv w L g) z)) → t σ = π) ∧
      (∀ R : ℕ, 2 ≤ R → ∃ B : SpectralTest L.D L.h,
        ∀ σ, B.A σ = if (A.label σ).1 ≤ R then 1 else 0) ∧
      (∀ R : ℕ, L.pl {σ | (A.label σ).1 ≤ R} < ⊤) ∧
      ∀ c : ℕ, ∀ J : JointLabel → Prop, (∀ p, J p → p.1.1 = c ∨ p.2.1 = c) →
        (∀ δ : ℝ, 0 < δ → localTestConclusion L.D A.label L.h t r c J δ) ∧
        ((∃ σ, J (twistPair A.label t σ)) ↔
          0 < L.pl.real {σ | J (twistPair A.label t σ)}) := by
  obtain ⟨t,V,inv,act⟩ := harmonic_tempered_twist w L χ sq hc exh fell
    (fun σ W cl stable ne => irr σ W ne cl stable) sep
  have hτ := mixed_trace_exact w
  refine ⟨t,V,inv,act,?_,harmonic_all_exact_cutoffs w L A hτ,?_,?_⟩
  · intro σ π U hu
    exact harmonic_twist_separated w L χ sq sep σ _ π (V σ) U (act σ) hu
  · exact conductor_measure L.D A.label L.h L.pl L.hp w L.ψ L.P L.H
      A.x A.family (place_normalized_character w L hτ)
  intro c J fixed
  let B := harmonicNormalizedFamily w L A
  have unused : ∀ σ, (B.label σ).1 ≠ 0 → B.x σ = 0 := by
    intro σ h
    exact if_neg h
  obtain ⟨_,_,tests⟩ := harmonic_pair_tests w L B χ sq t V act hc
    (fun σ v u => harmonic_full_dilation w L σ irr u v.val)
    (fun σ v atom => tt_at_atom w L atom (harmonic_full_zero w L σ irr v) rfl)
    unused irr sep (r:=r) (fun σ => bls σ _ (V σ) (act σ)) c
  refine ⟨tests J fixed,?_,?_⟩
  · rintro ⟨σ,hσ⟩
    exact harmonic_fell_mass w L A hτ t r c J le_rfl (tests J fixed _ (by norm_num))
      ⟨σ,fell σ,hσ⟩
  intro pos
  by_contra! he
  have empty : {σ | J (twistPair A.label t σ)} = ∅ := by
    exact Set.eq_empty_iff_forall_not_mem.mpr he
  rw [empty,measureReal_empty] at pos
  exact lt_irrefl _ pos

end QuadraticTwists.Hilbert.Hecke
