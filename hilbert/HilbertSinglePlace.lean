import HilbertGoodDiagonal

/-! §25. A single nonzero finite component. The character calculation
requires normalization at the chosen good place only. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F
local notation "P" => FinitePlace F
local notation "Q" => HeightOneSpectrum (𝓞 F)

def singlePlace (w : P) (y : fieldAt w) : U :=
  (0,⟨Pi.single (f:=fun v : Q => v.adicCompletion F) w.maximalIdeal y,by
    filter_upwards [Filter.eventually_cofinite_ne w.maximalIdeal] with v hv
    rw [Pi.single_eq_of_ne hv]
    exact zero_mem _⟩)

theorem single_same (w : P) (y : fieldAt w) :
    (singlePlace w y).2 w.maximalIdeal = y :=
  Pi.single_eq_same (f:=fun v : Q => v.adicCompletion F) _ _

theorem single_other (w : P) (y : fieldAt w) (v : P) (hv : v ≠ w) :
    (singlePlace w y).2 v.maximalIdeal = 0 :=
  Pi.single_eq_of_ne (f:=fun u : Q => u.adicCompletion F)
    (fun h => hv (FinitePlace.maximalIdeal_injective h)) _

variable [IsTotallyReal F]

theorem single_character (E : Finset P) (ψ : U → ℂ) (τ : ∀ w : P, fieldAt w → ℂ)
    (hψ : ψ 0 = 1)
    (h0 : ∀ w ∉ E, ∀ y ∈ w.maximalIdeal.adicCompletionIntegers F, τ w y = 1)
    (hp : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) * ∏ j, charOne (archCoord j (y.1 j)))
    (w : P) (hw : w ∉ E) (y : fieldAt w) : ψ (singlePlace w y) = τ w y := by
  have hreal : (∏ j : V, charOne (archCoord j 0)) = 1 := by simp [charOne]
  have he : (∏ᶠ v, τ v 0) = 1 := by
    have H : (∏ᶠ v, τ v 0) * (∏ j : V, charOne (archCoord j 0)) = 1 := (hp 0).symm.trans hψ
    rwa [hreal,mul_one] at H
  have hs : Function.mulSupport (fun v => τ v 0) ⊆ (E : Set P) := by
    intro v hv
    exact Classical.byContradiction fun h => hv (h0 v h _ (zero_mem _))
  rw [finprod_eq_prod_of_mulSupport_subset _ hs] at he
  have ht : Function.mulSupport (fun v => τ v ((singlePlace w y).2 v.maximalIdeal)) ⊆
      (↑(insert w E) : Set P) := by
    intro v hv
    by_cases hvw : v = w
    · subst v; exact mem_insert_self _ _
    apply mem_insert_of_mem
    apply hs
    intro h
    exact hv (by dsimp only; rw [single_other w y v hvw]; exact h)
  rw [hp,finprod_eq_prod_of_mulSupport_subset _ ht,prod_insert hw,single_same]
  have hr : (∏ v ∈ E, τ v ((singlePlace w y).2 v.maximalIdeal)) = 1 := by
    refine Eq.trans (prod_congr rfl ?_) he
    intro v hv
    rw [single_other w y v (fun h => hw (h ▸ hv))]
  rw [hr]
  change τ w y * 1 * (∏ j : V, charOne (archCoord j 0)) = _
  rw [hreal,mul_one,mul_one]

end QuadraticTwists.Hilbert.Hecke
