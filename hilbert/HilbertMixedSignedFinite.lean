import HilbertMixedFiniteBound
import HilbertMixedSignedGood

/-! §25. The signed regular product, retaining the original translated test. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset
open scoped Classical nonZeroDivisors
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
variable {S : Set (Ideal (𝓞 F))} {K : ℝ}
    (E : Finset (FinitePlace F))
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w))
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (mass : ∀ w ∉ E, ν w (unitShell w) = 1)
    (hc : ∀ w ∉ E, BallConductor (F:=F) w (τ w) 0)

variable {d : FinitePlace F → ℕ} (L : ∀ w ∈ E, TracePlace w (τ w) (d w))

def mixedSignedBad (t : Fˣ) : ℂ :=
  ∏ w : E, ∫ p, mixedExcluded w.val (L w.val w.property)
    (FinitePlace.embedding w.val.maximalIdeal (t:F)) p ∂mixedMeasure w.val (L w.val w.property)

def mixedSignedFinite (r : Places S K → ℕ) (t : Fˣ) : ℂ :=
  mixedSignedBad E τ L t * mixedSignedGood E ν τ r t

theorem mixed_signed_bad (t : Fˣ) :
    ‖mixedSignedBad E τ L t‖ ≤ mixedBadMass E τ L t := by
  rw [mixedSignedBad,norm_prod,mixedBadMass]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => norm_integral_le_integral_norm _)

include mass hc in
theorem mixed_signed_finite (r : Places S K → ℕ) (t : Fˣ) :
    ‖mixedSignedFinite E ν τ L r t‖ ≤ mixedFiniteMass E ν τ L r t := by
  rw [mixedSignedFinite,norm_mul,mixedFiniteMass]
  have h := mixed_signed_bad E τ L t
  exact mul_le_mul h (mixed_signed_good E ν τ mass hc r t) (norm_nonneg _)
    ((norm_nonneg _).trans h)

end QuadraticTwists.Hilbert.Hecke
