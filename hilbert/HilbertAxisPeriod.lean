import HilbertAxisContinuity
import HilbertUpperUnfold

/-! §24. Rational additive translation acts by the same rational
unipotent on the left at every place. The fixed right translation
by the different stays in its original position. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
variable {F K : Type} [Field F] [Field K]

theorem axisUnit_add (x y : K) : axisUnit (x+y) = axisUnit x * axisUnit y := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisUnit,Matrix.mul_apply,Fin.sum_univ_two,add_comm]

theorem axisUnit_map (φ : F →+* K) (a : F) :
    mapUnits₂ φ (axisUnit a) = axisUnit (φ a) := by
  apply Units.ext
  rw [mapUnits₂_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisUnit,RingHom.mapMatrix_apply]

theorem axisClass_add (φ : F →+* K) (a : F) (x : K) :
    localClass (axisUnit (φ a+x)) = pglMap φ (localClass (axisUnit a)) *
      localClass (axisUnit x) := by
  rw [axisUnit_add,map_mul,pglMap_lift,axisUnit_map]

variable [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F
attribute [local instance] axisAction
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

theorem axisFinite_add (a : F) (x : U) :
    axisFinite (a +ᵥ x) = finiteDiagonal F (localClass (axisUnit a)) * axisFinite x :=
  Subtype.ext (funext fun w => axisClass_add (finiteEmbedding w) a (finiteAxisCoord w x))

variable [IsTotallyReal F]

theorem axisReal_add (a : F) (x : U) :
    axisReal (a +ᵥ x) = realDiagonalPGL F (localClass (axisUnit a)) * axisReal x := by
  funext v
  have ha : realAxisCoord v (algebraMap F U a) = realEmbedding v a :=
    InfinitePlace.Completion.extensionEmbedding_of_isReal_coe (IsTotallyReal.isReal v) a
  change localClass (axisUnit (realAxisCoord v (algebraMap F U a + x))) = _
  rw [map_add,ha]
  exact axisClass_add (realEmbedding v) a (realAxisCoord v x)

variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))

theorem translatedAxis_add (a : F) (x : U) :
    translatedAxis E τ L (a +ᵥ x) =
      diagonalPGL F (localClass (axisUnit a)) * translatedAxis E τ L x := by
  rw [translatedAxis,axisFinite_add,axisReal_add,mul_assoc]
  rfl

theorem traceAxis_period (a : F) (x : U) :
    traceAxis E τ L (a +ᵥ x) = traceAxis E τ L x := by
  rw [traceAxis,translatedAxis_add]
  exact leftProjection_smul (diagonalPGL F).range
    ⟨_,⟨localClass (axisUnit a),rfl⟩⟩ (translatedAxis E τ L x)

end QuadraticTwists.Hilbert.Hecke
