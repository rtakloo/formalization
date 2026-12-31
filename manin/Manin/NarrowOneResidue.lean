import Manin.NarrowCounts
import Manin.DegreeOneIdeals
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! In absolute degree one, reindex the full ideal series by the positive
integers and apply the real right-hand limit for the Riemann zeta function. -/

namespace Manin

open Filter Topology
open scoped NumberField nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

theorem narrowOne_residue_limit (hK : Module.finrank ℚ K = 1) :
    Tendsto (fullZetaScaled K) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
  have hinj : Function.Injective (fun I : (Ideal (𝓞 K))⁰ => Ideal.absNorm I.val) := by
    intro I J h
    apply Subtype.ext
    exact (degreeOne_span_absNorm hK I.val).symm.trans
      ((congrArg (fun n : ℕ => Ideal.span ({(n : 𝓞 K)} : Set (𝓞 K))) h).trans
        (degreeOne_span_absNorm hK J.val))
  refine tendsto_sub_mul_tsum_nat_rpow.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 0 := ne_of_gt (lt_trans zero_lt_one (show 1 < s from hs))
  simp only [fullZetaScaled, one_div]
  congr 1
  symm
  apply hinj.tsum_eq (f := fun n : ℕ => ((n : ℝ) ^ s)⁻¹)
  intro n hn
  have hn' : n ≠ 0 := by
    rintro rfl
    exact hn (by simp [Real.zero_rpow hs'])
  refine ⟨⟨Ideal.span {(n : 𝓞 K)}, mem_nonZeroDivisors_of_ne_zero ?_⟩,
    degreeOne_absNorm_span hK n⟩
  exact mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hn')

theorem narrowOne_residue (hK : Module.finrank ℚ K = 1) :
    fullZetaResidue K = 1 :=
  (narrowOne_residue_limit hK).limUnder_eq

end Manin
