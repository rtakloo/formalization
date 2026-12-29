import HilbertHarmonicRadialGraph
import HilbertHarmonicNewvectorShifts
import HilbertSatakeRecurrence

/-! §23, lines 5215–5235. From a single newvector with the shell
values of Schmidt §2.4 and Fricke eigenvalue of Theorem 3.2.2 to
synchronized level tables for the mixed trace model. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "M" => ambientKirillov w L.D L.ψ L.P L.h L.H
local notation "S" => ambientRealization w L.D L.ψ L.P L.h L.H
local notation "t" => harmonicInverseUniformizer w

/-- Assemble the tables for the whole dual. All translates come from
the one specified newvector per representation. The coefficient b is
the first positive shell value, including in the ramified cases. -/
theorem harmonic_schmidt_tables
    (label : L.D.Ω → LocalLabel) (irr : ∀ i, harmonicHilbertIrred L.D i)
    (v : ∀ i, L.D.X i) (a : L.D.Ω → ℤ → ℂ)
    (base : ∀ i, ∀ n : ℤ, ∀ᵐ y ∂L.P.ν, ‖y‖ = q ^ (-n) → L.P.W i (v i) y = a i n)
    (neg : ∀ i, ∀ n < 0, a i n = 0)
    (unram : ∀ i, (label i).1 = 0 → ∃ α β : ℂ, ‖α‖ = 1 ∧ α*β = 1 ∧
      ∀ n : ℕ, a i n = satakeValue q α β n)
    (special : ∀ i, (label i).1 = 1 → ∃ δ : ℂ, δ^2 = 1 ∧
      ∀ n : ℕ, a i n = (δ / (q:ℂ)) ^ n)
    (deep : ∀ i, 2 ≤ (label i).1 → ∀ n : ℤ, a i n = if n = 0 then 1 else 0)
    (fix : ∀ i m, levelRep w (label i).1 m →
      L.D.ρ i (realizedRep w M S m) (v i) = v i)
    (eig : ∀ i, L.D.ρ i (frickeAt w M S (t).val (t).ne_zero (label i).1) (v i) =
      (labelSign (label i).2:ℂ) • v i) :
    ∃ (table : ∀ i, LevelTable w M S i (label i).1)
      (fr : ∀ i, FrickeData w M S (table i) (labelSign (label i).2:ℂ)),
      (∀ i, (fr i).a = (t).val) ∧
      (∀ i j, ∀ᵐ y ∂L.P.ν, ‖y‖ = 1 →
        L.P.W i (oldVector (table i).table j) y = if j = 0 then 1 else 0) ∧
      (∀ i, (label i).1 = 0 → ∃ α β : ℂ, ‖α‖ = 1 ∧ α*β = 1 ∧
        (table i).table.b = (α+β) * (Real.sqrt q:ℂ)⁻¹) ∧
      (∀ i, (label i).1 = 1 →
        (table i).table.b = (q:ℂ)⁻¹ ∨ (table i).table.b = -(q:ℂ)⁻¹) ∧
      (∀ i, (table i).table.b = a i 1) ∧
      (∀ i j, oldVector (table i).table j = harmonicNewShift w L i (v i) j) ∧
      (∀ i, (table i).table.a = a i) ∧
      (∀ i, oldVector (table i).table 0 = v i) ∧
      (∀ i j, ∀ n : ℤ, ∀ᵐ y ∂L.P.ν, ‖y‖ = q ^ (-n) →
        L.P.W i (oldVector (table i).table j) y = a i (n-j)) ∧
      ∀ i z, ∀ᵐ y ∂L.P.ν, ‖y‖ = 1 →
        ∃ k, L.P.W i ((table i).table.embed z) y = (table i).table.kir z 0 k := by
  have profile (i) : SchmidtValues q (label i).1 (a i) := by
    refine ⟨?_,neg i,?_,special i,deep i⟩
    · exact_mod_cast one_lt_absNorm w.maximalIdeal
    intro h
    obtain ⟨α,β,_,hab,ha⟩ := unram i h
    exact ⟨α,β,hab,ha⟩
  have shifts (i) := harmonic_new_shift_profile w L i (v i) irr (a i) (base i)
  have single (i) :
      ∃ (B : LevelTable w M S i (label i).1)
        (J : FrickeData w M S B (labelSign (label i).2:ℂ)),
        J.a = (t).val ∧ B.table.b = a i 1 ∧ B.table.a = a i ∧
        (∀ j, oldVector B.table j = harmonicNewShift w L i (v i) j) ∧
        ∀ z, ∀ᵐ y ∂L.P.ν, ‖y‖ = 1 →
          ∃ k, L.P.W i (B.table.embed z) y = B.table.kir z 0 k := by
    obtain ⟨T,res,ha,hb,old,compat⟩ := harmonic_radial_table w L i irr (label i).1 (a i 1)
      (a i) (harmonicNewShift w L i (v i)) (shifts i) (neg i) (schmidt_zero (profile i))
      (schmidt_unram (profile i)) (schmidt_special (profile i))
      (fun h n hn => (deep i h n).trans (if_neg hn.ne'))
    have sign : (labelSign (label i).2:ℂ)^2 = 1 := by
      cases h : (label i).2 <;> norm_num [labelSign]
    obtain ⟨B,J,hB,hJ⟩ := harmonic_new_level_fricke w L i (v i) T res old (fix i)
      _ sign (eig i)
    subst T
    exact ⟨B,J,hJ,hb,ha,old,compat⟩
  choose table fr common hb ha old compat using single
  refine ⟨table,fr,common,?_,?_,?_,hb,old,ha,?_,?_,compat⟩
  · intro i j
    rw [old]
    exact harmonic_new_shift_units w L i (v i) irr (a i) (base i) (schmidt_zero (profile i)) (neg i) j
  · intro i h
    obtain ⟨α,β,hα,hab,he⟩ := unram i h
    exact ⟨α,β,hα,hab,(hb i).trans ((he 1).trans (satake_one q α β))⟩
  · intro i h
    rw [hb]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (schmidt_special_square (profile i) h)
  · intro i
    exact (old i 0).trans (harmonic_new_shift_zero w L i (v i))
  · intro i j
    rw [old]
    exact shifts i j

end QuadraticTwists.Hilbert.Hecke
