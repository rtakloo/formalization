import Manin.SingleRow
import Manin.UnitaryRestore

/-! Lemma 8.3. Match the chosen geometric set of omitted primes even
when the Tate calculation used additional unramified deletions. -/
namespace Manin

open IsDedekindDomain
open scoped NumberField nonZeroDivisors

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra F K]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {V : ℕ → HeightOneSpectrum (𝓞 F)}
    {q Q : (Ideal (𝓞 K))⁰} {χ : NarrowIdele K →* ℂ} {A : ℝ}

theorem unitary_twist_restored (hQ : UnitaryNested q Q)
    (h : UnitaryCharacter q χ) (hz : OrdinaryZetaPole K A) (ht : UnitaryTate Q χ) :
    TwistInput (.twisted (narrowIdealWeight (q := q) χ)) :=
  unitary_twist_single h hz
    ((unitary_nested_tate_iff hQ h.2.2.2.2.1 (unitaryFullZeta_of_ordinary hz) h.2.1).mpr ht)

theorem unitary_row_restored (hV : Function.Injective V) (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v)
    (hQ : UnitaryNested (primeModulus K S) Q)
    (h : UnitaryCharacter (primeModulus K S) χ) (hz : OrdinaryZetaPole K A)
    (ht : UnitaryTate Q χ) (hk : SimplePoleTauberian) :
    ValidRow (placeNorm V) (twistRow hcov (.twisted (narrowIdealWeight (q := primeModulus K S) χ))) 0 :=
  unitary_row_single hV hcov h hz
    ((unitary_nested_tate_iff hQ h.2.2.2.2.1 (unitaryFullZeta_of_ordinary hz) h.2.1).mpr ht) hk

end Manin
