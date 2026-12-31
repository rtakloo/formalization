import Manin.PoleCount
import Manin.UnitaryRestore

/-! A12. The trivial character on the actual norm windows, obtained from
the ordinary deleted zeta series by the simple-pole Tauberian theorem. -/

namespace Manin

open NumberField Filter Topology
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

theorem unitary_trivial_windows (q : (Ideal (𝓞 K))⁰) (hz : UnitaryFullZeta K)
    (hk : SimplePoleTauberian) :
    Tendsto (fun X : ℝ => (∑ I ∈ normWindow q X, narrowIdealWeight (1 : NarrowIdele K →* ℂ) I) /
      (X : ℂ)) atTop (𝓝 (rayResidue q (fullZetaResidue K) : ℂ)) ∧
    Tendsto (fun X : ℝ => (∑ I ∈ normWindow q X, star (narrowIdealWeight (1 : NarrowIdele K →* ℂ) I)) /
      (X : ℂ)) atTop (𝓝 (rayResidue q (fullZetaResidue K) : ℂ)) := by
  have ht := Filter.tendsto_ofReal_iff.mpr (pole_count_deleted (unitary_deleted_zeta q hz) hk)
  simpa only [unitary_weight, MonoidHom.one_apply, star_one, Finset.sum_const,
    nsmul_eq_mul, mul_one, Complex.ofReal_div, Complex.ofReal_natCast] using And.intro ht ht

end Manin
