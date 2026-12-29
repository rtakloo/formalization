import HilbertWeightedHaar

/-! §§24–25. Given the local different exponents, take the additive
integer masses to be q^(-d/2). The ideal norm and the product of the
volume corrections are related here without a global normalization input.
The character-theoretic self-duality criterion is a separate issue. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Real Finset
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
attribute [local instance] adelicMeas adelicBorel localMeas localBorel localProper hHaar pairSigma pairInv

def differentScale (d : P → ℕ) (w : P) : ℝ≥0∞ :=
  ENNReal.ofReal (√((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^(d w)))⁻¹

theorem different_range (d : P → ℕ) (w : P) :
    differentScale d w ≠ 0 ∧ differentScale d w ≤ 1 := by
  have h : 1 ≤ (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) := by
    exact_mod_cast (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le
  have hp := Real.one_le_sqrt.mpr (one_le_pow₀ h (n := d w))
  unfold differentScale
  exact ⟨(ENNReal.ofReal_pos.mpr (inv_pos.mpr (zero_lt_one.trans_le hp))).ne',
    ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ hp)⟩

theorem different_volume (d : P → ℕ) (E : Finset P) :
    (∏ w ∈ E, differentScale d w) =
      ENNReal.ofReal (√(Ideal.absNorm (∏ w ∈ E, w.maximalIdeal.asIdeal ^ d w):ℝ))⁻¹ := by
  let f := fun w : P => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^(d w)
  have h : (∏ w ∈ E, √(f w)) = √(∏ w ∈ E, f w) := by
    apply (sq_eq_sq₀ (prod_nonneg fun _ _ => sqrt_nonneg _) (sqrt_nonneg _)).mp
    rw [← prod_pow,sq_sqrt (prod_nonneg fun w _ => by unfold f; positivity)]
    exact prod_congr rfl fun w _ => sq_sqrt (by unfold f; positivity)
  simp only [differentScale,map_prod,map_pow,Nat.cast_prod,Nat.cast_pow]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity),prod_inv_distrib]
  exact congrArg (fun t : ℝ => ENNReal.ofReal t⁻¹) h

variable [IsTotallyReal F] [Countable F]
theorem different_haar (d : P → ℕ) (E : Finset P) (h : ∀ w ∉ E, d w = 0) :
    ∃ μ : Measure A, μ.IsAddHaarMeasure ∧ SigmaFinite μ ∧
      μ (stdBox F) = ENNReal.ofReal (√(Ideal.absNorm
        (∏ w ∈ E, w.maximalIdeal.asIdeal ^ d w):ℝ))⁻¹ ∧
      ∀ T : Finset P, E ⊆ T → MeasurePreserving (adeleProj T)
        ((μ.prod μ).restrict ((cylinder T).prod (cylinder T))) (weightedHaar (differentScale d) T) := by
  rw [← different_volume]
  exact exists_weighted _ E (fun w hw => by simp [differentScale,h w hw])
    (fun w => ((different_range d w).2.trans_lt ENNReal.one_lt_top).ne)
    (fun w => (different_range d w).1)

end QuadraticTwists.Hilbert.Hecke
