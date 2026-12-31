import Manin.UnitaryBruhat
import Manin.UnitaryNormalization
import Manin.GlobalRow
import Manin.ValuationSchwartz

/-! Lemma 8.1. Construct the regular normalized measure and the pure
Schwartz–Bruhat tensor independently of analytic continuation. -/
namespace Manin
open NumberField MeasureTheory IsDedekindDomain
open scoped nonZeroDivisors
attribute [local instance] unitaryBorel

variable {K : Type} [Field K] [NumberField K]

theorem tensor_haar (K : Type) [Field K] [NumberField K] :
    ∃! μ : Measure (NarrowIdele K), UnitaryHaar μ :=
  unitaryHaar_exists_unique valuation_integer_compact

theorem tensor_data {q : (Ideal (𝓞 K))⁰} {χ : NarrowIdele K →* ℂ}
    (h : UnitaryCharacter q χ) :
    ∃ d : UnitaryArchData K, UnitaryReady q χ d ∧ UnitarySchwartzTest d ∧
      UnitaryPureTest (unitaryTest q χ d) ∧
      IsLocallyConstant (fun x : FiniteAdeleRing (𝓞 K) K => ∏ᶠ v, unitaryLocalTest q χ v (x v)) ∧
      HasCompactSupport (fun x : FiniteAdeleRing (𝓞 K) K => ∏ᶠ v, unitaryLocalTest q χ v (x v)) := by
  obtain ⟨d,hd⟩ := unitary_ready (arch_local_data unitary_matches_exists) h
  have hs : UnitarySchwartzTest d := ⟨fun _ => unitary_real_schwartz _,
    fun _ => unitary_complex_schwartz _,unitary_gaussian_tensor d⟩
  exact ⟨d,hd,hs,unitary_pure_test hd hs,valuation_finite_bruhat q h.1 h.2.1⟩

end Manin
