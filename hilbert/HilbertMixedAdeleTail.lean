import HilbertMixedAdelePair
import HilbertMixedRestrictedTail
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

local notation "A" => AdeleRing (𝓞 F) F

def mixedAdeleFinite (δ : Option F) (p : Aˣ × A) : ℂ :=
  ∏ᶠ w : P, mixedTestAt E τ L r w (δ.map (FinitePlace.embedding w.maximalIdeal))
    (mixedPair p.1 p.2 w)

theorem mixed_adele_tail (hc : ∀ w ∉ E, BallConductor (F:=F) w (τ w) 0)
    (δ : Option F) :
    ∃ U : Finset P, E ⊆ U ∧ ∀ T : Finset P, U ⊆ T →
      mixedAdeleFinite E τ L r δ =
        ((mixedCylinder T : Set Aˣ) ×ˢ (cylinder T : Set A)).indicator
          (fun p => ∏ w ∈ T, mixedTestAt E τ L r w (δ.map (FinitePlace.embedding w.maximalIdeal))
            (mixedPair p.1 p.2 w)) := by
  obtain ⟨U,hE,hU⟩ := mixed_restricted_tail E τ L r hc δ
  refine ⟨U,hE,fun T hT => ?_⟩
  funext p
  rw [mixedAdeleFinite,hU T hT (mixedPair p.1 p.2)]
  simp only [Set.indicator, mixed_pair_window, Set.mem_prod, SetLike.mem_coe]

end QuadraticTwists.Hilbert.Hecke
