import HilbertMatrixCutoffs
import HilbertShellAlgebra

/-! §23. Specialize the polynomial algebra to the local operators. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
  {τ : fieldAt w → ℂ} {d : ℕ} (M : KirillovModel (F:=F) w τ d)
  {t : LocalTests F} (R : TestRealization w M t)
  {σ : M.P.Ω} {c : ℕ} (L : LevelTable w M R σ c)
  {ε x : ℂ} (B : FrickeData w M R L ε) (C : CutoffData w M R L x)

def matrixShellOperators (hu : localUnitary M.P) : ShellOperators (M.P.h σ) c x ε where
  E := cutoffOp w M R L C
  V := signedOne w M R L B C
  J := frickeAction w M R L B
  unit := M.P.unit σ
  cutoff := by
    intro r hr v
    rw [cutoff_action w M R L B C hu r hr v]
    split <;> simp
  companion := fun v => (matrix_one w M R L B C hu v).2
  sign := fricke_deep w M R L B

end QuadraticTwists.Hilbert.Hecke
