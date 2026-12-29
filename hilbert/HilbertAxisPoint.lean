import HilbertDiagonalPGL
import HilbertTraceShift
import HilbertOmittedShell

/-! §24. Unipotent adelic points, with the left inverse applied before
taking the diagonal term. The fixed different translation is separate. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter
variable {F K : Type} [Field F] [Field K]

def axisUnit (u : K) : (LocalMat K)ˣ :=
  ⟨!![1,u;0,1],!![1,-u;0,1],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]⟩

def translatedUnit (u v : K) (φ : F →+* K) (m : GLRep F) : (LocalMat K)ˣ :=
  (axisUnit u)⁻¹ * (mapUnits₂ φ (detUnit m) * axisUnit v)

theorem translated_class (u v : K) (φ : F →+* K) (m : GLRep F) :
    (localClass (axisUnit u))⁻¹ *
      (pglMap φ (localClass (detUnit m)) * localClass (axisUnit v)) =
    localClass (translatedUnit u v φ m) := by
  rw [translatedUnit,map_mul,map_inv,map_mul]
  rfl

variable [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F

set_option maxHeartbeats 500000 in
def axisFinite (b : U) : FinitePGL F :=
  ⟨fun w => localClass (axisUnit (b.2 w.maximalIdeal)),by
    have h := eventually_cofinite.mpr (integral_cofinite (b,0))
    filter_upwards [h] with w hw
    have hb : ‖(b.2 w.maximalIdeal : fieldAt w)‖ ≤ 1 := (completion_le w.maximalIdeal _).mpr hw.1
    refine ⟨axisUnit (b.2 w.maximalIdeal),⟨?_,?_⟩,rfl⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [axisUnit,hb]
    · simp [axisUnit,Matrix.det_fin_two]⟩

variable [IsTotallyReal F]

def axisReal (b : U) (v : InfinitePlace F) : RealPGL :=
  localClass (axisUnit (archCoord v (b.1 v)))

end QuadraticTwists.Hilbert.Hecke
