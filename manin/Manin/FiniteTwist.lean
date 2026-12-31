import Manin.FiniteModulus
import Manin.IdealTwist

/-! Lemma 3.3. The finite-order route to a valid row requires only the
arithmetic count and the finite quotient comparison. It applies to the
original prime support even when the conductor required higher powers. -/
namespace Manin
open IsDedekindDomain Filter Topology
open scoped NumberField nonZeroDivisors

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] {V : ℕ → HeightOneSpectrum (𝓞 K)}
    {S : Finset (HeightOneSpectrum (𝓞 K))}

def FiniteCharacterInput (S : Finset (HeightOneSpectrum (𝓞 K))) (χ : NarrowIdele E →* ℂ) : Prop :=
  (2 ≤ Module.finrank ℚ E → ∃ α : ℝ, Tendsto (fullZetaScaled E) (𝓝[>] (1 : ℝ)) (𝓝 α) ∧
    ∀ n : ℕ, GRSEstimate ((primeModulus E S) ^ n * primeModulus E S) α) ∧
  (∀ n : ℕ, MilneModulus ((primeModulus E S) ^ n * primeModulus E S)) ∧
  Continuous χ ∧ (∃ n : ℕ, 0 < n ∧ ∀ x, χ x ^ n = 1) ∧
  NarrowUnramified (primeModulus E S) χ ∧
  (∀ a : Eˣ, χ (narrowDiagonal E a) = 1) ∧ χ ≠ 1

theorem finite_character_row (hV : Function.Injective V)
    (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v)
    {χ : NarrowIdele E →* ℂ} (h : FiniteCharacterInput S χ) :
    ValidRow (placeNorm V)
      (arithmeticRow (not_dvd_primeModulus_iff E hcov) (narrowIdealWeight χ)) 0 := by
  obtain ⟨hg,hm,hc,hf,hu,hd,hne⟩ := h
  obtain ⟨_,hQ,hrow⟩ := narrow_finite_valid_row S hV hcov hg hm χ hc hf hu hd hne
  rw [finite_row_modulus (not_dvd_primeModulus_iff E hcov) hQ χ]
  exact hrow

def FiniteTwistInput (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IdealTwist (primeModulus E S) → Prop
  | .omitted => True
  | .trivial => True
  | .twisted ψ => ∃ χ : NarrowIdele E →* ℂ, FiniteCharacterInput S χ ∧ ψ = narrowIdealWeight χ

omit [NumberField K] in
theorem finite_twist_bounds {t : IdealTwist (primeModulus E S)} (h : FiniteTwistInput S t) :
    TwistBounds t := by
  cases t with
  | omitted | trivial => trivial
  | twisted ψ =>
    obtain ⟨χ,hχ,rfl⟩ := h
    exact ⟨narrowIdealWeight_multiplicative χ,fun I => (norm_narrowIdealWeight χ hχ.2.2.2.1 I).le⟩

theorem validRow_finite_twist (hV : Function.Injective V)
    (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v) {α : ℝ}
    (hcnt : FieldCountInput (primeModulus E S) α)
    {t : IdealTwist (primeModulus E S)} (ht : FiniteTwistInput S t) :
    ValidRow (placeNorm V) (twistRow hcov t) (twistMean α t) := by
  cases t with
  | omitted => exact validRow_missing _
  | trivial =>
    change ValidRow (placeNorm V) (fieldRow E hcov) (rayResidue (primeModulus E S) α : ℂ)
    rw [rayResidue_primeModulus_complex]
    exact validRow_field E hV hcov hcnt
  | twisted ψ =>
    obtain ⟨χ,hχ,rfl⟩ := ht
    exact finite_character_row hV hcov hχ

end Manin
