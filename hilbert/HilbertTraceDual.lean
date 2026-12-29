import HilbertLatticeSum
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.DedekindDomain.Different

/-! §27. The trace dual, a uniform denominator, and the Haar
covolume in the totally real normalization. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Oscillation
open NumberField InfinitePlace
open scoped nonZeroDivisors Classical
variable {F : Type} [Field F] [NumberField F]
local notation "J" => FractionalIdeal (𝓞 F)⁰ F

def groupOf (I : J) := (I : Submodule (𝓞 F) F).toAddSubgroup

theorem dual_iff (I : Jˣ) (x : F) :
    x ∈ groupOf (FractionalIdeal.dual ℤ ℚ I.val) ↔
      ∀ a ∈ groupOf I.val, ∃ n : ℤ, (n:ℚ) = Algebra.trace ℚ F (x*a) := by
  unfold groupOf
  rw [FractionalIdeal.coe_dual ℤ ℚ I.ne_zero]
  change x ∈ Submodule.traceDual ℤ ℚ _ ↔ _
  rw [Submodule.mem_traceDual]
  simp only [Algebra.traceForm_apply, RingHom.mem_range, map_intCast,
    Submodule.mem_toAddSubgroup]
  rfl

theorem dual_formula (I : Jˣ) :
    FractionalIdeal.dual ℤ ℚ I.val = FractionalIdeal.dual ℤ ℚ (1 : J) * ↑I⁻¹ := by
  rw [← FractionalIdeal.dual_mul_self ℤ ℚ I.ne_zero,mul_assoc,I.mul_inv, mul_one]

theorem clear_group (I : J) :
    ∃ d : F, d ≠ 0 ∧ ∀ x ∈ groupOf I, ∃ a : 𝓞 F, (a:F) = d*x := by
  obtain ⟨d,hd,h⟩ := I.isFractional
  refine ⟨d,?_,fun x hx => ?_⟩
  · exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp hd)
  · obtain ⟨a,ha⟩ := h x hx
    exact ⟨a,ha⟩

def idealCov (I : Jˣ) : ℝ := (FractionalIdeal.absNorm I.val : ℝ) * Real.sqrt |(discr F : ℝ)|

theorem covolume_real [IsTotallyReal F] (I : Jˣ) :
    ZLattice.covolume (mixedEmbedding.idealLattice F I) = idealCov I := by
  rw [mixedEmbedding.covolume_idealLattice,IsTotallyReal.nrComplexPlaces_eq_zero,
    pow_zero,mul_one,idealCov]

theorem idealCov_pos [IsTotallyReal F] (I : Jˣ) : 0 < idealCov I := by
  rw [← covolume_real]
  exact ZLattice.covolume_pos _ _

end QuadraticTwists.Hilbert.Oscillation
