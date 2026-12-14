import QuadraticTwists.Poisson
import QuadraticTwists.FirstMoment
import Mathlib.Analysis.Fourier.ZMod

/-! # Primitive Gauss data by David Loeffler's DFT formula in Mathlib -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Gauss
open ZMod Finset Poisson
open scoped ZMod

variable {q : ℕ} [NeZero q]

theorem representative (j : Fin q) : finEquiv q j = (j.val : ZMod q) := by
  rw [← ZMod.natCast_zmod_val (finEquiv q j)]
  congr 1
  cases q with
  | zero => exact (Nat.not_lt_zero _ j.isLt).elim
  | succ => rfl

theorem fourier_expansion (χ : DirichletCharacter ℂ q) (t : ℤ) :
    (∑ x : Fin q, χ x.val * phase q t x.val) = 𝓕 χ (-(t:ZMod q)) := by
  rw [dft_apply]
  refine Fintype.sum_equiv (finEquiv q).toEquiv _ _ ?_
  intro x
  simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, representative,
    mul_neg, neg_neg, smul_eq_mul]
  have e : stdAddChar ((x.val:ZMod q)*(t:ZMod q)) = phase q t x.val := by
    rw [mul_comm, ← Int.cast_natCast,← Int.cast_mul, stdAddChar_coe]
    simp [phase,mul_assoc]
  rw [e,mul_comm]


omit [NeZero q] in
theorem involution (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) :
    χ⁻¹ = χ := by
  exact inv_eq_of_mul_eq_one_right (by rw [← sq,hχ])

theorem shift (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hχ : χ ^ 2 = 1)
    (k : ZMod q) :
    𝓕 χ k = χ (-k) * gaussSum χ stdAddChar := by
  rw [hp.fourierTransform_eq_inv_mul_gaussSum,involution χ hχ]

theorem square (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hχ : χ ^ 2 = 1) :
    gaussSum χ stdAddChar ^ 2 = (q:ℂ) * χ (-1) := by
  have hf : 𝓕 χ = fun k => χ (-k) * gaussSum χ stdAddChar := funext (shift χ hp hχ)
  have h := congrFun (dft_dft χ) (1 : ZMod q)
  rw [hf, dft_mul_const,dft_comp_neg] at h
  simpa only [shift χ hp hχ,neg_neg,map_one,one_mul,smul_eq_mul,sq] using h

theorem absolute (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hχ : χ ^ 2 = 1) :
    ‖gaussSum χ stdAddChar‖ = Real.sqrt q := by
  have h := congrArg norm (square χ hp hχ)
  have he : ‖χ (-1)‖ = 1 := by simpa using χ.unit_norm_eq_one (-1 : (ZMod q)ˣ)
  rw [norm_pow,norm_mul,he,mul_one,Complex.norm_natCast] at h
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt h)


def character (D : Twist) : ℤ →* ℂ where
  toFun n := D.χ (n : ZMod D.q)
  map_one' := by simp
  map_mul' := by intros; simp

def data (D : Twist) : Primitive := by
  letI : NeZero D.q := ⟨D.positive.ne'⟩
  refine ⟨D.q,D.positive,character D,?_,?_,?_,gaussSum D.χ stdAddChar,?_,
    absolute D.χ D.primitive D.quadratic,?_⟩
  · intro x k
    change D.χ ((x + D.q*k:ℤ) : ZMod D.q) = D.χ (x : ZMod D.q)
    simp
  · intro k h
    rw [← Separation.CRT.isUnit_residue]
    exact by_contra (fun hn => h (D.χ.map_nonunit hn))
  · intro k
    exact D.χ.norm_le_one (k:ZMod D.q)
  · intro t
    change (∑ x : Fin D.q, D.χ ((x.val:ℤ) : ZMod D.q) * phase D.q t x.val) =
      gaussSum D.χ stdAddChar * D.χ (t : ZMod D.q)
    simp_rw [Int.cast_natCast]
    rw [fourier_expansion,shift _ D.primitive D.quadratic,neg_neg,mul_comm]
  · change gaussSum D.χ stdAddChar ^ 2 = (D.q:ℂ) * D.χ ((-1:ℤ) : ZMod D.q)
    simpa using square D.χ D.primitive D.quadratic

theorem nat_value (D : Twist) (n : ℕ) : (data D).χ n = D.value n := by
  change D.χ ((n:ℤ) : ZMod D.q) = _
  rw [Int.cast_natCast]
  rfl

theorem neg_one (D : Twist) : (data D).χ (-1) = D.χ (-1) := by
  change D.χ ((-1:ℤ) : ZMod D.q) = _
  simp

end QuadraticTwists.Arithmetic.Gauss
