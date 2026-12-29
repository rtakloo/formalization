import HilbertMixedTailFinite
import HilbertRestrictedTest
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

local notation "R" => RestrictedProduct (fun w : P => fieldAt w × fieldAt w) mixedBox Filter.cofinite

theorem mixed_restricted_tail (hc : ∀ w ∉ E, BallConductor (F:=F) w (τ w) 0)
    (δ : Option F) :
    ∃ U : Finset P, E ⊆ U ∧ ∀ T : Finset P, U ⊆ T → ∀ x : R,
      (∏ᶠ w : P, mixedTestAt E τ L r w (δ.map (FinitePlace.embedding w.maximalIdeal)) (x w)) =
        (restrictedWindow mixedBox T).indicator (fun y : R =>
          ∏ w ∈ T, mixedTestAt E τ L r w (δ.map (FinitePlace.embedding w.maximalIdeal)) (y w)) x := by
  obtain ⟨U,hE,hU⟩ := mixed_tail_finite E τ L r hc δ
  refine ⟨U,hE,fun T hT x => ?_⟩
  exact restricted_finprod (A := mixedBox) (s := T)
    (f := fun w : P => mixedTestAt E τ L r w (δ.map (FinitePlace.embedding w.maximalIdeal)))
    (fun w hw => hU w (fun hw' => hw (hT hw'))) x

end QuadraticTwists.Hilbert.Hecke
