import HilbertAxisPeriod
import HilbertRightQuotient

/-! §24. Right translation on the arithmetic quotient. With n(x)a(Δ)
as the axis representative, the increment b acts on the right by
a(Δ)⁻¹ n(b) a(Δ). The quotient projection stores the inverse class. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "U" => AdeleRing (𝓞 F) F
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

def axisUnipotent (x : U) : TraceGroup F := (axisFinite x, axisReal x)

theorem axisUnipotent_add (x b : U) :
    axisUnipotent (x+b) = axisUnipotent x * axisUnipotent b := by
  apply Prod.ext
  · apply Subtype.ext
    funext w
    change localClass (axisUnit (finiteAxisCoord w (x+b))) =
      localClass (axisUnit (finiteAxisCoord w x)) * localClass (axisUnit (finiteAxisCoord w b))
    rw [map_add,axisUnit_add,map_mul]
  funext v
  change localClass (axisUnit (realAxisCoord v (x+b))) =
    localClass (axisUnit (realAxisCoord v x)) * localClass (axisUnit (realAxisCoord v b))
  rw [map_add,axisUnit_add,map_mul]

theorem axisUnipotent_zero : axisUnipotent (0 : U) = 1 := by
  apply mul_left_cancel (a := axisUnipotent (0 : U))
  rw [← axisUnipotent_add,zero_add,mul_one]

theorem axisUnipotent_neg (b : U) : axisUnipotent (-b) = (axisUnipotent b)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← axisUnipotent_add,add_neg_cancel,axisUnipotent_zero])

variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))

def axisDelta : TraceGroup F := (finiteShift E τ L, 1)

theorem translatedAxis_factor (x : U) :
    translatedAxis E τ L x = axisUnipotent x * axisDelta E τ L := by
  change (axisFinite x * finiteShift E τ L,axisReal x) =
    (axisFinite x * finiteShift E τ L,axisReal x * 1)
  rw [mul_one]

theorem translatedAxis_zero : translatedAxis E τ L 0 = axisDelta E τ L := by
  rw [translatedAxis_factor,axisUnipotent_zero,one_mul]

theorem translatedAxis_right (x b : U) :
    translatedAxis E τ L x * ((axisDelta E τ L)⁻¹ * axisUnipotent b * axisDelta E τ L) =
      translatedAxis E τ L (x+b) := by
  rw [translatedAxis_factor,translatedAxis_factor,axisUnipotent_add]
  simp only [mul_assoc,mul_inv_cancel_left]

theorem axisRight_finite (b : U) (w : FinitePlace F) :
    ((axisDelta E τ L)⁻¹ * axisUnipotent b * axisDelta E τ L).1 w =
      localClass (axisUnit ((finiteDelta E τ L w)⁻¹ * finiteAxisCoord w b)) := by
  change (finiteShift E τ L w)⁻¹ * localClass (axisUnit (finiteAxisCoord w b)) *
    finiteShift E τ L w = _
  rw [finiteShift_coordinate,shift_inv,shiftAt,shiftAt,pglAt_lift,pglAt_lift,
    ← map_mul,← map_mul]
  apply congrArg localClass
  apply Units.ext
  let a := finiteDelta E τ L w
  have ha : a ≠ 0 := finiteDelta_ne E τ L w
  let z := finiteAxisCoord w b
  change diagAt w a⁻¹ * !![1,z;0,1] * diagAt w a = !![1,a⁻¹*z;0,1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagAt,Matrix.mul_apply,Fin.sum_univ_two,ha]

theorem axisRight_real (b : U) (v : InfinitePlace F) :
    ((axisDelta E τ L)⁻¹ * axisUnipotent b * axisDelta E τ L).2 v =
      localClass (axisUnit (realAxisCoord v b)) := by
  change (1:RealPGL)⁻¹ * axisReal b v * 1 = _
  rw [inv_one,one_mul,mul_one]
  rfl

theorem traceAxis_right (x b : U) :
    quotientRight (diagonalPGL F).range
      ((axisDelta E τ L)⁻¹ * axisUnipotent b * axisDelta E τ L) (traceAxis E τ L x) =
      traceAxis E τ L (x+b) := by
  rw [traceAxis,quotientRight_project,translatedAxis_right,traceAxis]

end QuadraticTwists.Hilbert.Hecke
