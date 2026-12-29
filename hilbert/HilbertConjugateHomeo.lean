import HilbertOldLevel

/-! §24. Conjugation by the fixed inverse-different matrix is a
homeomorphism of the actual local projective matrix quotient. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Matrix
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w

theorem conjugate_inverse (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (e : b = a⁻¹)
    (g : ProjectiveAt w) :
    conjugateAt w b hb (conjugateAt w a ha g) = g := by
  subst b
  refine Quotient.inductionOn g ?_
  intro m
  change projAt w (conjugateRep w a⁻¹ hb (conjugateRep w a ha m)) = projAt w m
  apply congrArg (projAt w)
  apply Subtype.ext
  rw [diagonal_conjugates,diagonal_conjugates,inv_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha]

theorem conjugate_continuous (a : K) (ha : a ≠ 0) :
    Continuous (conjugateAt w a ha) := by
  have hp : Continuous (projAt w) := continuous_coinduced_rng
  rw [((projective_open w).isQuotientMap hp Quotient.mk_surjective).continuous_iff]
  have hc : Continuous (conjugateRep w a ha) := by
    apply Continuous.subtype_mk
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  exact hp.comp hc

def conjugateHomeo (a : K) (ha : a ≠ 0) : ProjectiveAt w ≃ₜ ProjectiveAt w where
  toFun := conjugateAt w a ha
  invFun := conjugateAt w a⁻¹ (inv_ne_zero ha)
  left_inv := conjugate_inverse w a a⁻¹ ha (inv_ne_zero ha) rfl
  right_inv := conjugate_inverse w a⁻¹ a (inv_ne_zero ha) ha (inv_inv a).symm
  continuous_toFun := conjugate_continuous w a ha
  continuous_invFun := conjugate_continuous w _ _

end QuadraticTwists.Hilbert.Hecke
