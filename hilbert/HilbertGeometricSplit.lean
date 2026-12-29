import HilbertRationalBruhat
import HilbertUpperCharacter

/-! §§24–25. Geometric side with fixed a(Δ) conjugation absorbed into f.
The coefficient uses n(-x)γn(y) and ψ(y-x). The open test is evaluated
on the reflected first coordinate, the upper test on a negative entry.
The factor D below is the entire WW divisor. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Matrix
open scoped ComplexConjugate
variable {F : Type} [Field F] [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "ι" => algebraMap F U
local notation "M₂" => Matrix (Fin 2) (Fin 2) U
attribute [local instance] planeAction

def shiftMatrix (z : U × U) (M : Matrix (Fin 2) (Fin 2) F) : M₂ :=
  !![1,-z.1;0,1] * M.map ι * !![1,z.2;0,1]

def adelicUpper (r : Fˣ) (t : U) : M₂ := !![ι (r:F),-t;0,1]

theorem shift_upper (z : U × U) (r : Fˣ) (b : F) :
    shiftMatrix z (upperRep r b) = adelicUpper r (ι b + z.1 - ι (r:F)*z.2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shiftMatrix,upperRep,adelicUpper,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  ring

theorem shift_open (z : U × U) (d : Fˣ) (x y : F) :
    shiftMatrix z (cell (-x) y (d:F)) =
      openMatrix (-(ι x+z.1)) (ι y+z.2) (ι (d:F)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shiftMatrix,cell,openMatrix,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;> ring

def scalarFixed (f : M₂ → ℂ) := ∀ (c : Fˣ) (M : M₂), f (ι (c:F) • M) = f M

def geometricTerm (f : M₂ → ℂ) (hf : scalarFixed f) (z : U × U) : RationalPGL F → ℂ :=
  Quotient.lift (fun g : GLRep F => f (shiftMatrix z g.val)) (by
    rintro M N ⟨c,hc⟩
    change f (shiftMatrix z M.val) = f (shiftMatrix z N.val)
    rw [← hc]
    have he : ((c:F) • M.val).map ι = ι (c:F) • M.val.map ι := by
      ext i j
      simp [map_mul]
    unfold shiftMatrix
    rw [he,Matrix.mul_smul,Matrix.smul_mul,hf])

def upperOrbital (f : M₂ → ℂ) (D : ℂ) (r : Fˣ) (t : U) :=
  f (adelicUpper r t) / D

def openOrbital (ψ : U → ℂ) (f : M₂ → ℂ) (D : ℂ) (d : Fˣ) (z : U × U) :=
  ψ (z.1+z.2) * f (openMatrix z.1 z.2 (ι (d:F))) / D

def reflectPlane (z : U × U) : U × U := (-z.1,z.2)

theorem geometric_split (ψ : U → ℂ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hp : ∀ b : F, ψ (ι b) = 1)
    (f : M₂ → ℂ) (hf : scalarFixed f) (D : ℂ) (z : U × U)
    (hs : Summable (geometricTerm f hf z)) :
    ψ (z.2-z.1) * (∑' g, geometricTerm f hf z g) / D =
      (∑' r, upperSeries ψ (upperOrbital f D r) r z) +
      ∑' p : Fˣ × (F × F), openOrbital ψ f D p.1 (reflectPlane (p.2 +ᵥ z)) := by
  rw [bruhat_sum _ hs,mul_add,add_div,← tsum_mul_left,← tsum_mul_left,
    ← tsum_div_const,← tsum_div_const]
  congr 1
  · apply tsum_congr
    intro r
    rw [upperSeries,mul_div_assoc,← tsum_div_const]
    congr 1
    apply tsum_congr
    intro b
    change f (shiftMatrix z (upperRep r b)) / D = _
    rw [shift_upper]
    rfl
  apply tsum_congr
  rintro ⟨d,x,y⟩
  change ψ (z.2-z.1) * f (shiftMatrix z (cell (-x) y (d:F))) / D =
    ψ (-(ι x+z.1)+(ι y+z.2)) * f (openMatrix (-(ι x+z.1)) (ι y+z.2) (ι (d:F))) / D
  rw [shift_open,show -(ι x+z.1)+(ι y+z.2) = ι (y-x)+(z.2-z.1) by rw [map_sub]; ring,
    ha (ι (y-x)),hp,one_mul]

theorem twisted_geometric_split (ψ : U → ℂ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hp : ∀ b : F, ψ (ι b) = 1) (hu : ∀ x, ‖ψ x‖ = 1)
    (f : M₂ → ℂ) (hf : scalarFixed f) (D : ℂ) (z : U × U)
    (hs : Summable (geometricTerm f hf z)) :
    conj (ψ z.1) * conj (conj (ψ z.2)) * (∑' g, geometricTerm f hf z g) / D =
      (∑' r, upperSeries ψ (upperOrbital f D r) r z) +
      ∑' p : Fˣ × (F × F), openOrbital ψ f D p.1 (reflectPlane (p.2 +ᵥ z)) := by
  have h0 : ψ 0 = 1 := by simpa using hp 0
  have he (x : U) : conj (ψ x) = ψ (-x) := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero) : ψ x ≠ 0)
    rw [← ha,neg_add_cancel,h0,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
    norm_num
  rw [starRingEnd_self_apply,he,mul_comm (ψ (-z.1)),← ha,← sub_eq_add_neg]
  exact geometric_split ψ ha hp f hf D z hs

end QuadraticTwists.Hilbert.Hecke
