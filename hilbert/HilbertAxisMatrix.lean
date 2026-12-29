import HilbertAxisPoint

/-! §24. Projecting n(-x)γn(y) gives exactly the finite and real
matrices used to evaluate the Euler product, before taking classes. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
variable {F : Type} [Field F] [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F

def finiteAxisCoord (w : FinitePlace F) : U →+* fieldAt w where
  toFun a := a.2 w.maximalIdeal
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem translated_val {K : Type} [Field K] (p : U →+* K) (φ : F →+* K)
    (hp : ∀ x, p (algebraMap F U x) = φ x) (z : U × U) (m : GLRep F) :
    (translatedUnit (p z.1) (p z.2) φ m).val = p.mapMatrix (shiftMatrix z m.val) := by
  have hl : p.mapMatrix !![1,-z.1;0,1] = ((axisUnit (p z.1))⁻¹).val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply,axisUnit]
  have hr : p.mapMatrix !![1,z.2;0,1] = (axisUnit (p z.2)).val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply,axisUnit]
  have hm : p.mapMatrix (m.val.map (algebraMap F U)) = (mapUnits₂ φ (detUnit m)).val := by
    ext i j
    exact hp (m.val i j)
  rw [shiftMatrix,map_mul,map_mul,hl,hm,hr,mul_assoc]
  rfl

def finiteTranslated (z : U × U) (m : GLRep F) (w : FinitePlace F) : InvertibleAt w :=
  unitDet (translatedUnit (finiteAxisCoord w z.1) (finiteAxisCoord w z.2) (finiteEmbedding w) m)

theorem finite_translated_val (z : U × U) (m : GLRep F) (w : FinitePlace F) :
    (finiteTranslated z m w).val = matrixFinite w (shiftMatrix z m.val) :=
  translated_val (finiteAxisCoord w) (finiteEmbedding w) (fun _ => rfl) z m

theorem finite_translated_class (z : U × U) (m : GLRep F) (w : FinitePlace F) :
    ((axisFinite z.1)⁻¹ * (finiteDiagonal F (localClass (detUnit m)) * axisFinite z.2)) w =
      pglAtHomeo w (projAt w (finiteTranslated z m w)) := by
  rw [finiteTranslated,pglAt_lift,detUnit_unitDet]
  exact translated_class _ _ _ _

variable [IsTotallyReal F]

def realAxisCoord (v : InfinitePlace F) : U →+* ℝ where
  toFun a := archCoord v (a.1 v)
  map_one' := map_one (archCoord v)
  map_zero' := map_zero (archCoord v)
  map_mul' _ _ := map_mul (archCoord v) _ _
  map_add' _ _ := map_add (archCoord v) _ _

theorem real_translated_test (z : U × U) (m : GLRep F) (v : InfinitePlace F)
    (n : ℕ) (even : Even (n+1)) :
    realTestPGL n even ((axisReal z.1 v)⁻¹ *
      (realDiagonalPGL F (localClass (detUnit m)) v * axisReal z.2 v)) =
      realProjector n (matrixReal v (shiftMatrix z m.val)) := by
  refine Eq.trans (congrArg (realTestPGL n even)
    (translated_class (realAxisCoord v z.1) (realAxisCoord v z.2) (realEmbedding v) m)) ?_
  refine Eq.trans (realTest_lift n even _) (congrArg (realProjector n) ?_)
  exact translated_val (realAxisCoord v) (realEmbedding v)
    (InfinitePlace.Completion.extensionEmbedding_of_isReal_coe (IsTotallyReal.isReal v)) z m

end QuadraticTwists.Hilbert.Hecke
