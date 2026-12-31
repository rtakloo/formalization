import Manin.UnitaryConjugate
import Manin.FullRow

/-! Lemma 8.3. The unselected case needs the Tate comparison only
for the given character. Reflection supplies its conjugate. -/
namespace Manin

open IsDedekindDomain
open scoped NumberField nonZeroDivisors

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra F K]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {V : ℕ → HeightOneSpectrum (𝓞 F)}
    {q : (Ideal (𝓞 K))⁰} {χ : NarrowIdele K →* ℂ} {A : ℝ}

theorem unitary_twist_single (h : UnitaryCharacter q χ) (hz : OrdinaryZetaPole K A)
    (ht : UnitaryTate q χ) :
    TwistInput (.twisted (narrowIdealWeight (q := q) χ)) :=
  unitary_twist_input h (unitary_deleted_zeta q (unitaryFullZeta_of_ordinary hz))
    ht (unitary_reflect_tate ht)

theorem unitary_row_single (hV : Function.Injective V) (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v)
    (h : UnitaryCharacter (primeModulus K S) χ) (hz : OrdinaryZetaPole K A)
    (ht : UnitaryTate (primeModulus K S) χ) (hk : SimplePoleTauberian) :
    ValidRow (placeNorm V) (twistRow hcov (.twisted (narrowIdealWeight (q := primeModulus K S) χ))) 0 :=
  unitary_valid_row_full hV hcov h hz ht (unitary_reflect_tate ht) hk

end Manin
