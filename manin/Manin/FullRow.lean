import Manin.FullResidue
import Manin.UnitaryRow

/-! Lemma 8.3. Deduce the vanishing arithmetic row from the
ordinary Dedekind zeta pole before removal of any Euler factors. -/
namespace Manin

open IsDedekindDomain
open scoped NumberField

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra F K]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {V : ℕ → HeightOneSpectrum (𝓞 F)}
    {χ : NarrowIdele K →* ℂ} {A : ℝ}

theorem unitary_valid_row_full (hV : Function.Injective V) (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v)
    (h : UnitaryCharacter (primeModulus K S) χ) (hz : OrdinaryZetaPole K A)
    (ht : UnitaryTate (primeModulus K S) χ) (ht' : UnitaryTate (primeModulus K S) (unitaryConj χ))
    (hk : SimplePoleTauberian) :
    ValidRow (placeNorm V) (twistRow hcov (.twisted (narrowIdealWeight (q := primeModulus K S) χ))) 0 :=
  unitary_valid_row hV hcov h (unitary_deleted_zeta _ (unitaryFullZeta_of_ordinary hz)) ht ht' hk

end Manin
