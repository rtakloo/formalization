import HilbertWhittakerShell
import HilbertSphericalCover
import HilbertAxisDelta

/-! §24. Values at the normalizing point of the prescribed local
Whittaker functions. The good-place formula uses the Satake sum
of v1 lines 5491–5494, with the same q^(-j/2) as shellWeight.
The identification of these functions on the actual automorphic
tensor and the global factorization are separate obligations. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped Classical

def lowestWhittaker (l : ℕ) (y : ℝ) : ℂ :=
  if 0 < y then ↑(y^l * Real.exp (-2*Real.pi*y)) else 0

theorem lowest_whittaker_one (l : ℕ) :
    lowestWhittaker l 1 = ↑(Real.exp (-2*Real.pi)) := by
  simp [lowestWhittaker]

theorem lowest_whittaker_product {V : Type} [Fintype V] (l : V → ℕ) :
    (∏ v, lowestWhittaker (l v) 1) = ↑(Real.exp (-2*Real.pi*Fintype.card V)) := by
  simp_rw [lowest_whittaker_one]
  rw [prod_const,card_univ,mul_comm (-2*Real.pi),Real.exp_nat_mul,Complex.ofReal_pow]

variable {F : Type} [Field F] [NumberField F]

def sphericalWhittaker (w : FinitePlace F) (α : ℂˣ) (j : ℕ) : ℂ :=
  (shellWeight w j : ℂ) * ∑ i ∈ range (j+1), (α : ℂ) ^ (2*(i:ℤ)-(j:ℤ))

theorem spherical_whittaker_zero (w : FinitePlace F) (α : ℂˣ) :
    sphericalWhittaker w α 0 = 1 := by
  simp [sphericalWhittaker,shellWeight]

variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (σ : ∀ w (hw : w ∈ E), (L w hw).D.Ω) (α : ∀ w : FinitePlace F, w ∉ E → ℂˣ)

/-- The restriction to unit arguments of the unramified profile. -/
def sphericalWhittakerUnit (w : FinitePlace F) (a : ℂˣ) (_y : {y : fieldAt w // ‖y‖ = 1}) : ℂ :=
  sphericalWhittaker w a 0

def finiteWhittakerAtDelta (w : FinitePlace F) : ℂ :=
  if hw : w ∈ E then
    whittakerAt w (L w hw) (σ w hw) ((L w hw).h (σ w hw)) (finiteDelta E τ L w)
  else sphericalWhittakerUnit w (α w hw)
    ⟨finiteDelta E τ L w, by rw [finiteDelta_off E τ L w hw,norm_one]⟩

theorem finite_whittaker_delta (w : FinitePlace F) :
    finiteWhittakerAtDelta E τ L σ α w = 1 := by
  unfold finiteWhittakerAtDelta
  split
  · rename_i hw
    rw [finiteDelta,dif_pos hw]
    exact whittaker_shell_value w (L w hw) (σ w hw)
  · exact spherical_whittaker_zero w _

theorem finite_whittaker_product :
    (∏ᶠ w, finiteWhittakerAtDelta E τ L σ α w) = 1 := by
  simp [finite_whittaker_delta]

theorem whittaker_product (l : (InfinitePlace F) → ℕ) :
    (∏ᶠ w, finiteWhittakerAtDelta E τ L σ α w) * (∏ v, lowestWhittaker (l v) 1) =
      ↑(Real.exp (-2*Real.pi*Fintype.card (InfinitePlace F))) := by
  rw [finite_whittaker_product,one_mul,lowest_whittaker_product]

theorem whittaker_product_degree [IsTotallyReal F] (l : (InfinitePlace F) → ℕ) :
    (∏ᶠ w, finiteWhittakerAtDelta E τ L σ α w) * (∏ v, lowestWhittaker (l v) 1) =
      ↑(Real.exp (-2*Real.pi*Module.finrank ℚ F)) := by
  rw [whittaker_product,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero,add_zero,IsTotallyReal.finrank F]

end QuadraticTwists.Hilbert.Hecke
