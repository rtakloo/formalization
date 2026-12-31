import Manin.UnitaryGlobal
import Manin.UnitaryRamification
import Manin.ValuationCompact
import Manin.SingleRow

/-! Lemmas 8.1 and 8.3. Apply the integral comparison to an actual row.
Only the archimedean classification is needed from the local data. -/

namespace Manin

open IsDedekindDomain
open scoped NumberField nonZeroDivisors

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra F K]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {V : ℕ → HeightOneSpectrum (𝓞 F)}
    {q : (Ideal (𝓞 K))⁰} {χ : NarrowIdele K →* ℂ} {A : ℝ}

def ArchClassification (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ χ : NarrowIdele K →* ℂ, Continuous χ → (∀ x, ‖χ x‖ = 1) →
    ∃ d : UnitaryArchData K, UnitaryMatches χ d

theorem arch_local_data (ha : ArchClassification K) : UnitaryLocalData K :=
  ⟨valuation_integer_compact, ha⟩

theorem global_twist_input (h : UnitaryCharacter q χ) (hz : OrdinaryZetaPole K A)
    (ha : ArchClassification K) (hm : UnitaryMellin)
    (hc : UnitaryContinuation K) (hf : UnitaryFactorization K) :
    TwistInput (.twisted (narrowIdealWeight (q := q) χ)) :=
  unitary_twist_single h hz (unitary_global_tate h (unitaryFullZeta_of_ordinary hz)
    (arch_local_data ha) hm hc hf)

theorem global_unitary_row (hV : Function.Injective V) (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v)
    (h : UnitaryCharacter (primeModulus K S) χ) (hz : OrdinaryZetaPole K A)
    (ha : ArchClassification K) (hm : UnitaryMellin)
    (hc : UnitaryContinuation K) (hf : UnitaryFactorization K) (hk : SimplePoleTauberian) :
    ValidRow (placeNorm V) (twistRow hcov (.twisted (narrowIdealWeight (q := primeModulus K S) χ))) 0 :=
  unitary_row_single hV hcov h hz (unitary_global_tate h (unitaryFullZeta_of_ordinary hz)
    (arch_local_data ha) hm hc hf) hk

end Manin
