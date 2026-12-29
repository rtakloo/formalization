import HilbertMixedExceptionalMass
import HilbertMixedGoodProduct

/-! §25. The common finite matrix test uses the original local
functions with a single right translation by the inverse different. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))

variable {S : Set (Ideal (𝓞 F))} {K : ℝ} (r : Places S K → ℕ)
def mixedTestAt (w : P) (δ : Option (fieldAt w)) (p : fieldAt w × fieldAt w) :=
  τ w p.2 * finiteTest r E (originalTests E τ L) w
    (mixedMatrix p.1 δ p.2 * rowScale (finiteDelta E τ L w) 1)

theorem mixed_test_at_bad (w : P) (hw : w ∈ E) (δ : Option (fieldAt w))
    (p : fieldAt w × fieldAt w) :
    mixedTestAt E τ L r w δ p = τ w p.2 * mixedOriginal w (L w hw)
      (mixedMatrix p.1 δ p.2 * rowScale (L w hw).Δ 1) := by
  simp only [mixedTestAt,finiteDelta,dif_pos hw,finiteTest,if_pos hw,originalTests,mixedOriginal]

theorem mixed_test_at_good (w : P) (hw : w ∉ E) (δ : Option (fieldAt w))
    (p : fieldAt w × fieldAt w) :
    mixedTestAt E τ L r w δ p =
      τ w p.2 * finiteTest r E (originalTests E τ L) w (mixedMatrix p.1 δ p.2) := by
  have h : rowScale (1:fieldAt w) 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rowScale]
  rw [mixedTestAt,finiteDelta_off E τ L w hw,h,mul_one]

end QuadraticTwists.Hilbert.Hecke
