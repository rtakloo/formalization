import Manin.BigEulerBridge
import Manin.BigFieldTests
import Manin.BigFromBoxes

/-! Proposition 11.1. The same field and measure hypotheses give both
the untested angular input and the angular limit with a bounded product
test supported on the exceptional coordinates. Rechoose the presentation
when enlarging that set, keeping the target measure and height fixed. -/
namespace Manin
open MeasureTheory Filter Topology Asymptotics IsDedekindDomain Set
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}
    {V : ℕ → HeightOneSpectrum (𝓞 K)} {A Ω : Type*} [Fintype A]
    {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J] (ℓ κ : J → ℝ)
    (F : ↥(bigCritical ℓ κ) → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)]
    [∀ j, Algebra K (F j)] {ρ : ↥(bigCritical ℓ κ) → ℝ}
    {X : ℕ → Type} [∀ n, MeasurableSpace (X n)]
    {μ : ∀ n, Measure (X n)} [∀ n, IsFiniteMeasure (μ n)] {R : ∀ n, Set (X n)}
    {ε : ℝ} {u : ∀ n, X n → ↥(bigCritical ℓ κ) → ℝ}
    {Z : (↥S ⊕ A) → Type*} [∀ s, MeasurableSpace (Z s)]
    {ν : ∀ s, Measure (Z s)} [∀ s, IsFiniteMeasure (ν s)]
    {v : ∀ s, Z s → ↥(bigCritical ℓ κ) → ℝ}
    (hV : Function.Injective V) (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w)
    (hc : ∀ j, FieldCountInput (primeModulus (F j) S) (ρ j))
    (hp : ∀ n, μ n (R n) ≠ 0) (hR : ∀ n, MeasurableSet (R n)) (hε : 0 < ε)
    (ha : (fun n => (μ n).real (R n) - 1) =O[atTop] (fun n => placeNorm V n ^ (-(1 + ε))))
    (hu : ∀ n, Measurable (u n)) (hn : ∀ n x, 0 ≤ u n x)
    (h0 : ∀ n, ∀ x ∈ R n, u n x = 0) (hv : ∀ s, Measurable (v s))
    (he : LocalEstimate (placeNorm V) ε (fun j => fieldRow (F j) hcov) μ u (fun _ _ => 1))
    {Y : Type*} [MeasurableSpace Y] {dg : Measure Y} {H : Y → ℝ} {w : Y → J → ℝ}
    (hℓ : ∀ j, 0 < ℓ j) (hH : ∀ y, 0 < H y) (hm : Measurable H)
    (hw : Measurable w) (hr : ∀ j, ∃ r : ℝ, ∀ g, r ≤ w g j)
    (hh : ∀ g, Real.log (H g) = ∑ j, ℓ j * w g j)
    {p : ↥(restrictedSpace R) × (∀ s, Z s) → Y}
    (hπ : Measurable p)
    (hdg : bigTilt dg H (bigA ℓ κ) =
      ((restrictedMeasure hp hR (summable_prime_reference_errors hV hε ha)).prod
        (Measure.pi ν)).map p)
    (hsum : (fun y => bigHeightProjection ℓ κ (w y)) ∘ p =
      fun y => (∑' n, u n (y.1.val n)) + ∑ s, v s (y.2 s))
    (e : ((↥S ⊕ A) ⊕ ℕ) ≃ Ω)
    {ζ : ↥(bigCritical ℓ κ) → Ω → ℝ} (hζ : ∀ j s, ζ j (e s) = bigFieldZeta (F j) V s)
    {I : Ω → ℝ}

include hc hu hn h0 hv he hℓ hH hm hw hr hh hπ hdg hsum hζ

theorem big_adelic_input (hI : ∀ i, 0 < I i)
    (hT : ∀ s, I (e (.inl s)) = (ν s).real univ)
    (hU : ∀ n, I (e (.inr n)) = (μ n).real univ) :
    BigAngularInput ℓ κ ρ ζ I dg H := by
  have hproj := (bigHeightProjection ℓ κ).continuous.measurable.comp hw
  obtain ⟨hb,_,ht⟩ := big_field_plain (ν := ν) F hV hcov hc hp hR hε ha hu hn h0 hv he
    hπ hdg hproj hsum e hζ hT hU
  have hs := big_euler_summable F hV hcov hc e hε hu he hU (ζ := ζ)
    (fun j n => hζ j (.inr n))
  exact big_projected_input ℓ κ hℓ hH hm hw hr hh hb hI hs ht

theorem big_adelic_test {φ : ∀ s, Z s → ℝ} {C : (↥S ⊕ A) → ℝ} {f : Y → ℝ}
    (hφ : ∀ s, Measurable (φ s)) (hbφ : ∀ s x, ‖φ s x‖ ≤ C s)
    (hf : Measurable f) (hbf : ∃ c : ℝ, ∀ y, ‖f y‖ ≤ c)
    (hweight : f ∘ p = fun y => ∏ s, φ s (y.2 s))
    (hT : ∀ s, I (e (.inl s)) = ∫ x, φ s x ∂ν s)
    (hU : ∀ n, I (e (.inr n)) = (μ n).real univ) :
    BigTestAngular dg H f (bigA ℓ κ) (bigB ℓ κ) (bigLeading ρ I ζ * bigSliceMass ℓ κ) := by
  have hproj := (bigHeightProjection ℓ κ).continuous.measurable.comp hw
  obtain ⟨hb,_,ht⟩ := big_field_tests (ν := ν) F hV hcov hc hp hR hε ha hu hn h0 hv he
    hπ hdg hproj hsum e hζ hφ hbφ hf hweight hT hU
  exact big_projected_test ℓ κ hℓ hH hm hw hr hh hb hf hbf ht

end Manin
