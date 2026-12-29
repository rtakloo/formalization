import HilbertTracePlace
import HilbertExceptionalMass

/-! §§23–25. Assemble the common tests over S and identify their
torus product with the product of Plancherel integrals. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "D" => differentIdeal ℤ (𝓞 F)
attribute [local instance] localMeas localBorel localProper hHaar
variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))

def traceTests : LocalTests F where
  test := fun w => if h : w ∈ E then placeTest w (L w h) else 0
  cont := by
    intro w
    split
    · exact (place_regular w _).1
    exact continuous_const
  compact := by
    intro w
    split
    · exact (place_regular w _).2
    exact HasCompactSupport.zero

theorem test_at (w : P) (hw : w ∈ E) :
    (traceTests E τ L).test w = placeTest w (L w hw) := dif_pos hw

def familyExceptional : ExceptionalData E (traceTests E τ L) τ where
  model := fun w hw => placeModel w (L w hw)
  matrix := fun w hw => placeRealization w (L w hw) _ (test_at E τ L w hw)
  action := fun w hw => place_dilation w (L w hw) _ (test_at E τ L w hw)
  real := fun _ _ _ => Complex.ofReal_im _

def familyIntegral (w : P) : ℝ :=
  if hw : w ∈ E then ∫ σ, (L w hw).B.A σ ∂(L w hw).pl else 1

theorem torus_product_integral :
    torusProduct (familyExceptional E τ L) = ∏ w ∈ E, familyIntegral E τ L w := by
  apply prod_congr rfl
  intro w hw
  rw [exceptional_transform _ w hw,familyIntegral,dif_pos hw]
  change (∫ σ, ((L w hw).B.A σ:ℂ) ∂(L w hw).pl).re = _
  rw [integral_complex_ofReal,Complex.ofReal_re]

end QuadraticTwists.Hilbert.Hecke
