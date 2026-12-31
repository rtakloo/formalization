import Manin.NarrowConductor
import Manin.DegreeOneIdeals

/-! In degree one the positive norm generators transport equality of
unit residues to equality of narrow classes, including at modulus one. -/

namespace Manin

open scoped NumberField nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

/-- Equal norm residues give the two positive witnesses for the narrow relation. -/
theorem narrowOne_class_eq (hK : Module.finrank ℚ K = 1) {q : (Ideal (𝓞 K))⁰}
    {I J : PrimeToIdeal q}
    (h : coprimeClass (Ideal.absNorm q.val) (degreeOneIdealEquiv hK q I) =
      coprimeClass (Ideal.absNorm q.val) (degreeOneIdealEquiv hK q J)) :
    narrowClass I = narrowClass J := by
  let e := degreeOneQuotientEquiv hK q
  have lift (L : PrimeToIdeal q) :
      e (coprimeClass (Ideal.absNorm q.val) (degreeOneIdealEquiv hK q L)) =
        Ideal.Quotient.mk q.val (Ideal.absNorm L.val : 𝓞 K) := by
    rw [coprimeClass, ZMod.coe_unitOfCoprime, degreeOneIdealEquiv_val, map_natCast, map_natCast]
  have hn (L : PrimeToIdeal q) : Ideal.absNorm L.val ≠ 0 :=
    mt Ideal.absNorm_eq_zero_iff.mp L.property.1
  have hp (σ : K →+* ℝ) (L : PrimeToIdeal q) :
      0 < σ (algebraMap (𝓞 K) K (Ideal.absNorm L.val : 𝓞 K)) := by
    rw [map_natCast, map_natCast]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hn L))
  apply narrowClass_eq_iff.mpr
  refine ⟨Ideal.absNorm I.val, Ideal.absNorm J.val, Nat.cast_ne_zero.mpr (hn I),
    Nat.cast_ne_zero.mpr (hn J), ?_, ?_, fun σ => iff_of_true (hp σ I) (hp σ J), ?_⟩
  · rw [← lift I]
    exact (Units.isUnit _).map e
  · rw [← lift I, ← lift J, h]
  · rw [degreeOne_span_absNorm hK, degreeOne_span_absNorm hK, mul_comm]

end Manin
