import HilbertMixedUniform
import HilbertMixedGoodProduct

/-! §25. Identify the regular integrand for the actual finite test
outside the exceptional set, including unindexed places. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
variable {S : Set (Ideal (𝓞 F))} {K : ℝ}
    (E : Finset (FinitePlace F)) (t : LocalTests F)
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w))
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (mass : ∀ w ∉ E, ν w (unitShell w) = 1)
    (hc : ∀ w ∉ E, BallConductor (F:=F) w (τ w) 0)

def mixedActualGood (r : Places S K → ℕ) (x : Fˣ) (w : P)
    (p : fieldAt w × fieldAt w) : ℂ :=
  τ w p.2 * finiteTest r E t w
    (mixedMatrix p.1 (some (FinitePlace.embedding w.maximalIdeal (x:F))) p.2)

theorem mixed_actual_eq (r : Places S K → ℕ) (x : Fˣ) (w : P) (hw : w ∉ E) :
    mixedActualGood E t τ r x w =
      mixedRegularGood w (τ w) (FinitePlace.embedding w.maximalIdeal (x:F)) (mixedPower r w) := by
  funext p
  by_cases h : ∃ j : Places S K, goodPlace j = w <;>
    simp only [mixedActualGood,mixedRegularGood,finiteTest,if_neg hw,mixedPower,h,
      ↓reduceDIte]

include mass hc in
theorem mixed_actual_good
    (inv : ∀ w ∉ E, ∀ a : fieldAt w, a ≠ 0 → MeasurePreserving (fun z => a*z) (ν w) (ν w))
    (r : Places S K → ℕ) (x : Fˣ) (w : P) (hw : w ∉ E) :
    Integrable (mixedActualGood E t τ r x w) ((ν w).prod (localHaar w.maximalIdeal)) ∧
    (∫ p, ‖mixedActualGood E t τ r x w p‖ ∂(ν w).prod (localHaar w.maximalIdeal)) =
      mixedGoodAbs ν τ r x w := by
  rw [mixed_actual_eq E t τ r x w hw]
  exact ⟨(mixed_regular_bound w (ν w) (inv w hw) (mass w hw) (τ w) (hc w hw)
    _ (mixedPower r w)).1,rfl⟩

end QuadraticTwists.Hilbert.Hecke
