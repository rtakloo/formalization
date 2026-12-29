import HilbertLocalTorus
import HilbertConductorCharacter
import HilbertDiagonalMass

/-! §§23–25. Insert the actual torus integrals at all exceptional
places. The local model and transform are relative data. No value
of the unipotent or torus integral is supplied. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "D" => differentIdeal ℤ (𝓞 F)
attribute [local instance] localMeas localBorel localProper hHaar

structure ExceptionalData (E : Finset P) (t : LocalTests F) (τ : ∀ w : P, fieldAt w → ℂ) where
  model : ∀ w ∈ E, KirillovModel (F:=F) w (τ w) (localExponent D w)
  matrix : ∀ w h, TestRealization w (model w h) t
  action : ∀ w h, dilationLaw w (model w h) (matrix w h)
  real : ∀ w h σ, ((model w h).P.A σ).im = 0

variable {E : Finset (FinitePlace F)} {t : LocalTests F} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
  (L : ExceptionalData E t τ)

def exceptionalMass (w : P) : ℂ :=
  if h : w ∈ E then torusMass w (L.model w h) (L.matrix w h) else 1

def torusProduct : ℝ := ∏ w ∈ E, (exceptionalMass L w).re

theorem exceptional_transform (w : P) (hw : w ∈ E) :
    exceptionalMass L w = ∫ σ, (L.model w hw).P.A σ ∂(L.model w hw).P.pl := by
  have h := torus_scalar w (L.model w hw) (L.matrix w hw) (L.action w hw)
  rw [exceptionalMass,dif_pos hw,h.1,h.2]

theorem exceptional_real :
    (∏ w ∈ E, exceptionalMass L w) = (torusProduct L : ℂ) := by
  rw [torusProduct,Complex.ofReal_prod]
  apply prod_congr rfl
  intro w hw
  rw [exceptional_transform L w hw]
  let M := L.model w hw
  have hi : (∫ σ, M.P.A σ ∂M.P.pl).im = 0 := by
    have he : (∫ σ, (M.P.A σ).im ∂M.P.pl) = (∫ σ, M.P.A σ ∂M.P.pl).im := integral_im M.iA
    rw [← he]
    simp [M,L.real]
  simpa [hi] using (Complex.re_add_im (∫ σ, M.P.A σ ∂M.P.pl)).symm

theorem exceptional_diagonal
    (hc : ∀ w, BallConductor (F:=F) w (τ w) (localExponent D w)) :
    exceptionalIdentity E t τ (exceptionalMass L) := by
  intro w hw
  rw [exceptional_transform L w hw]
  exact realized_diagonal w (L.model w hw) (hc w) (conductor_character w (hc w)).1
    t (L.matrix w hw)

end QuadraticTwists.Hilbert.Hecke
