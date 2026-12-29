import HilbertHarmonicDualLevels
import HilbertHarmonicNewvectorShifts
import HilbertHarmonicSignedQuarter

/-! §23, lines 5199–5206. One normalized mixed family for all twists,
using the almost everywhere unit restrictions of the oldvectors. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "M" => ambientKirillov w L.D L.ψ L.P L.h L.H
local notation "S" => ambientRealization w L.D L.ψ L.P L.h L.H
local notation "u₀" => harmonicInverseUniformizer w

theorem harmonic_sampled_dual
    (label : L.D.Ω → LocalLabel)
    (table : ∀ i, LevelTable w M S i (label i).1)
    (fr : ∀ i, FrickeData w M S (table i) (labelSign (label i).2:ℂ))
    (common : ∀ i, (fr i).a = (u₀).val)
    (units : ∀ i j, ∀ᵐ y ∂L.P.ν, ‖y‖ = 1 →
      L.P.W i (oldVector (table i).table j) y = if j = 0 then 1 else 0)
    (unram : ∀ i, (label i).1 = 0 → ∃ α β : ℂ, ‖α‖ = 1 ∧ α*β = 1 ∧
      (table i).table.b = (α+β) * (Real.sqrt q:ℂ)⁻¹)
    (special : ∀ i, (label i).1 = 1 →
      (table i).table.b = (q:ℂ)⁻¹ ∨ (table i).table.b = -(q:ℂ)⁻¹)
    (finite : ∀ r a, FiniteDimensional ℂ (invariantSpace L.D (harmonicDualLevel w L r) a))
    (dim : ∀ r a, Module.finrank ℂ (invariantSpace L.D (harmonicDualLevel w L r) a) = r+1-(label a).1) :
    ∃ A : MixedFamily w L, A.label = label ∧ A.family.a = (u₀).val ∧
      (∀ i j, oldVector (A.family.table i).table j = oldVector (table i).table j) ∧
      (∀ i, (A.family.table i).table.b = (table i).table.b) ∧
      (∀ i, |A.x i| ≤ satakeRadius q) ∧ (∀ i, (label i).1 ≠ 0 → A.x i = 0) ∧
      ∀ (χ : Kˣ →* ℂ) (sq : ∀ x, χ x ^ 2 = 1),
        (∀ σ π, ∀ U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π,
          (∀ g v, L.D.ρ π g (U v) = U (L.D.ρ σ g v)) → σ = π) →
        Continuous χ → harmonicExhaustiveTemperedDual w L →
        (∀ σ, harmonicFell L.D σ) → (∀ σ, harmonicHilbertIrred L.D σ) →
        ∀ r : ℕ, ((∀ u : Kˣ, ‖u.val‖ = 1 → χ u = 1) ∨
          (0 < r ∧ ∀ σ π, ∀ U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π,
            (∀ g z, L.D.ρ π (originalEquiv w L g) (U z) =
              harmonicLocalDet χ sq g • U (L.D.ρ σ (originalEquiv w L g) z)) →
            (label π).1 ≤ max (label σ).1 (2*r))) →
        ∃ (t : L.D.Ω → L.D.Ω) (V : ∀ σ, L.D.X σ ≃ₗᵢ[ℂ] L.D.X (t σ)),
          Function.Involutive t ∧ harmonicRelativeInput w L A t r ∧
          (∀ σ g z, L.D.ρ (t σ) (originalEquiv w L g) (V σ z) =
            harmonicLocalDet χ sq g • V σ (L.D.ρ σ (originalEquiv w L g) z)) ∧
          (∀ σ π, ∀ U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π,
            (∀ g z, L.D.ρ π (originalEquiv w L g) (U z) =
              harmonicLocalDet χ sq g • U (L.D.ρ σ (originalEquiv w L g) z)) → t σ = π) ∧
          (∀ R : ℕ, 2 ≤ R → ∃ B : SpectralTest L.D L.h,
            ∀ σ, B.A σ = if (label σ).1 ≤ R then 1 else 0) ∧
          (∀ R : ℕ, L.pl {σ | (label σ).1 ≤ R} < ⊤) ∧
          ∀ c : ℕ, ∀ J : JointLabel → Prop, (∀ p, J p → p.1.1 = c ∨ p.2.1 = c) →
            (∀ δ : ℝ, 0 < δ → localTestConclusion L.D label L.h t r c J δ) ∧
            ((∃ σ, J (twistPair label t σ)) ↔
              0 < L.pl.real {σ | J (twistPair label t σ)}) := by
  have hq : 1 < q := by exact_mod_cast one_lt_absNorm w.maximalIdeal
  have param (i : L.D.Ω) : ∃ x : ℝ, |x| ≤ satakeRadius q ∧
      ((label i).1 ≠ 0 → x = 0) ∧
      ((label i).1 = 0 → (table i).table.b = (1+((table i).table.q:ℂ)⁻¹) * (x:ℂ)) := by
    by_cases h : (label i).1 = 0
    · obtain ⟨α,β,hα,hβ,hb⟩ := unram i h
      obtain ⟨x,hx,he⟩ := real_satake_parameter hq α β hα hβ
      exact ⟨x,hx,fun n => (n h).elim,fun _ => by rw [(table i).residue,hb,he]⟩
    exact ⟨0,by rw [abs_zero]; exact (satake_radius hq).1,fun _ => rfl,fun n => (h n).elim⟩
  choose x radius unused sat using param
  have sp (i) (h : (label i).1 = 1) :
      (table i).table.b^2 = (((table i).table.q:ℂ)⁻¹)^2 := by
    rw [(table i).residue]
    rcases special i h with he|he <;> simp [he]
  let B := harmonicFamilyOfUnits w L label x table units fr (u₀).val (u₀).ne_zero common
    (harmonicDualLevel w L) (fun _ _ => Iff.rfl)
    (fun r => (harmonic_dual_level_topology w L r).1)
    (fun r => (harmonic_dual_level_topology w L r).2)
    (harmonic_dual_level_mass w L) finite dim sat sp
  let A : MixedFamily w L := ⟨label,x,B,unram⟩
  refine ⟨A,rfl,rfl,fun _ _ => rfl,fun _ => rfl,radius,unused,?_⟩
  intro χ sq sep hc exh fell irr r bound
  have bls (σ π) (U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π)
      (hU : ∀ g z, L.D.ρ π (originalEquiv w L g) (U z) =
        harmonicLocalDet χ sq g • U (L.D.ρ σ (originalEquiv w L g) z)) :
      (A.label π).1 ≤ max (A.label σ).1 (2*r) := by
    rcases bound with hu|⟨_,h⟩
    · rw [(harmonic_unramified_projective w L A σ π U χ sq hu hU).1]
      exact le_max_left _ _
    exact h σ π U hU
  obtain ⟨t,V,inv,act,rest⟩ := harmonic_relative_tests w L A χ sq sep hc exh fell irr r bls
  exact ⟨t,V,inv,⟨χ,sq,sep,hc,exh,fell,irr,bls,fun σ => ⟨V σ,act σ⟩⟩,act,rest⟩

end QuadraticTwists.Hilbert.Hecke
