import HilbertAxisMatrix
import HilbertAxisDelta
import HilbertProductExpansion

/-! §24. Evaluate the group kernel on n(x)a(Δ), n(y)a(Δ) and
transport the actual HasSum statement to rational classes. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "U" => AdeleRing (𝓞 F) F
variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))

def translatedAxis (b : U) : FinitePGL F × (InfinitePlace F → RealPGL) :=
  (axisFinite b * finiteShift E τ L,axisReal b)

variable (S : Set (Ideal (𝓞 F))) (K : ℝ) (I : Ideal (𝓞 F))
  (n : InfinitePlace F → ℕ) (even : ∀ j, Even (n j+1))

local notation "R" => heckeExponents (S:=S) (K:=K) I

def axisTerm (z : U × U) (γ : (diagonalPGL F).range) : ℂ :=
  productTest (finitePGLTest R E (originalTests E τ L)) n even
    ((translatedAxis E τ L z.1)⁻¹ * (γ.val * translatedAxis E τ L z.2))

omit [IsTotallyReal F] in
theorem finite_axis_eval (z : U × U) (m : GLRep F) :
    finitePGLTest R E (originalTests E τ L)
      ((axisFinite z.1 * finiteShift E τ L)⁻¹ *
        (finiteDiagonal F (localClass (detUnit m)) * (axisFinite z.2 * finiteShift E τ L))) =
    ∏ᶠ w, finiteTest R E (traceTests E τ L) w (matrixFinite w (shiftMatrix z m.val)) := by
  refine Eq.trans (shifted_kernel_term (S:=S) (K:=K) E τ L I _ _ _
    (finiteTranslated z m) (finite_translated_class z m)) ?_
  exact finprod_congr fun w => congrArg (finiteTest R E (traceTests E τ L) w)
    (finite_translated_val z m w)

theorem axisTerm_eq (z : U × U) (x : RationalPGL F) :
    axisTerm E τ L S K I n even z (diagonalEquiv F x) =
      geometricTerm (eulerTest n R E (traceTests E τ L))
        (euler_scalar n even R E (traceTests E τ L)) z x := by
  obtain ⟨m,rfl⟩ := Quotient.mk_surjective x
  refine congrArg₂ (· * ·) (finite_axis_eval E τ L S K I z m) ?_
  exact Finset.prod_congr rfl fun v _ => real_translated_test z m v (n v) (even v)

theorem axis_hasSum_iff (z : U × U) (a : ℂ) :
    HasSum (axisTerm E τ L S K I n even z) a ↔
      HasSum (geometricTerm (eulerTest n R E (traceTests E τ L))
        (euler_scalar n even R E (traceTests E τ L)) z) a := by
  rw [← (diagonalEquiv F).hasSum_iff]
  exact iff_of_eq (congrArg (fun f => HasSum f a)
    (funext (axisTerm_eq E τ L S K I n even z)))

end QuadraticTwists.Hilbert.Hecke
