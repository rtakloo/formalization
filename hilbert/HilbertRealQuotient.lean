import HilbertEulerScalar
import Mathlib.Topology.Algebra.Group.Quotient

/-! §24. Invertible real matrices modulo all nonzero scalars. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Topology

abbrev RealMat := Matrix (Fin 2) (Fin 2) ℝ

theorem real_det_ne (g : RealMatˣ) : g.val.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero

def realScalars : Subgroup RealMatˣ where
  carrier := {g | ∃ a : ℝˣ, g.val = a.val • (1 : RealMat)}
  one_mem' := ⟨1,by simp⟩
  mul_mem' := by
    rintro g h ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a*b, by rw [Units.val_mul,ha,hb,Matrix.smul_mul,Matrix.mul_smul,
      one_mul,Units.val_mul,mul_smul]⟩
  inv_mem' := by
    rintro g ⟨a,ha⟩
    refine ⟨a⁻¹,?_⟩
    have he := g.val_inv
    rw [ha, Matrix.smul_mul, one_mul] at he
    rw [← he, Units.val_inv_eq_inv_val, inv_smul_smul₀ a.ne_zero]
    rfl

instance realScalars_normal : realScalars.Normal where
  conj_mem := by
    rintro g ⟨a,ha⟩ h
    exact ⟨a,by rw [Units.val_mul,Units.val_mul,ha,Matrix.mul_smul,
      Matrix.smul_mul,mul_one,← Units.val_mul,mul_inv_cancel,Units.val_one]⟩

abbrev RealPGL := RealMatˣ ⧸ realScalars

def realClass : RealMatˣ →* RealPGL := QuotientGroup.mk' realScalars

theorem real_class_scale {g h : RealMatˣ} (he : realClass g = realClass h) :
    ∃ a : ℝˣ, h.val = a.val • g.val := by
  obtain ⟨a,ha⟩ := (QuotientGroup.eq (s := realScalars) (a := g) (b := h)).mp he
  refine ⟨a,?_⟩
  have eq := congrArg (fun z : RealMat => g.val * z) ha
  dsimp only at eq
  rw [← Units.val_mul, ← mul_assoc, mul_inv_cancel, one_mul, Matrix.mul_smul, mul_one] at eq
  exact eq

def realDescend {E : Type} (f : RealMat → E)
    (hf : ∀ M : RealMat, ∀ a : ℝˣ, f (a.val • M) = f M) : RealPGL → E :=
  Quotient.lift (fun g => f g.val) (by
    intro g h he
    obtain ⟨a,ha⟩ := real_class_scale (g:=g) (h:=h) (Quotient.sound he)
    change f g.val = f h.val
    rw [ha, hf])

def realTestPGL (n : ℕ) (even : Even (n+1)) : RealPGL → ℂ :=
  realDescend (realProjector n) (fun M a => real_scalar n even M a.ne_zero)

theorem realTest_lift (n : ℕ) (even : Even (n+1)) (g : RealMatˣ) :
    realTestPGL n even (realClass g) = realProjector n g.val := rfl

def frobSq (M : RealMat) := M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2

def matHeight (M : RealMat) := Real.sqrt (frobSq M) / Real.sqrt |M.det|

theorem height_scale (M : RealMat) (a : ℝˣ) : matHeight (a.val • M) = matHeight M := by
  have he : frobSq (a.val • M) = a.val^2 * frobSq M := by
    simp only [frobSq,Matrix.smul_apply,smul_eq_mul]; ring
  rw [matHeight,he,Matrix.det_smul,Fintype.card_fin,abs_mul,abs_of_nonneg (sq_nonneg _),
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,
    mul_div_mul_left _ _ (abs_ne_zero.mpr a.ne_zero)]
  rfl

def realHeight : RealPGL → ℝ := realDescend matHeight height_scale

theorem height_lift (g : RealMatˣ) : realHeight (realClass g) = matHeight g.val := rfl

theorem realHeight_cont : Continuous realHeight := by
  apply (QuotientGroup.isQuotientMap_mk realScalars).continuous_iff.mpr
  change Continuous (fun g : RealMatˣ => Real.sqrt (frobSq g.val) / Real.sqrt |g.val.det|)
  have hv : Continuous (fun g : RealMatˣ => g.val) := Units.continuous_val
  have entry (i j : Fin 2) : Continuous (fun g : RealMatˣ => g.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hv)
  apply Continuous.div
  · exact (((((entry 0 0).pow 2).add ((entry 0 1).pow 2)).add ((entry 1 0).pow 2)).add ((entry 1 1).pow 2)).sqrt
  · simp only [Matrix.det_fin_two]
    exact (((entry 0 0).mul (entry 1 1)).sub ((entry 0 1).mul (entry 1 0))).abs.sqrt
  exact fun g => (Real.sqrt_pos.mpr (abs_pos.mpr (real_det_ne g))).ne'

end QuadraticTwists.Hilbert.Hecke
