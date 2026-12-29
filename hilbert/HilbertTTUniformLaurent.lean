import HilbertTTGammaLog
import HilbertTTSingularConstant
import HilbertTTDivisorMellin
import HilbertMollifierFullEvent
import HilbertMixedBProduct
import HilbertMixedMass
import HilbertDifferentDiscriminant
import HilbertProjectorPhase

/-!
# §26, TeX 5970–5988. Uniform Laurent evaluation on all away ideals

The two Boolean indices of U indicate the Weyl cell and the lower
transform, in that order. The inputs U are the individual local quotients
after deleting the local zeta factors. Their derivatives are unrestricted.
-/

noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Filter Topology
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
set_option maxHeartbeats 160000
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "𝔇" => differentIdeal ℤ (𝓞 F)

theorem tt_deleted_residue (E : Finset P) (κ : ℝ) :
    (κ : ℂ) / zetaWW E = (excludedResidue (removedPrimeIdeals E) κ : ℂ) := by
  have hi : Function.Injective (fun w : P => w.maximalIdeal.asIdeal) :=
    fun _ _ e => FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.ext e)
  rw [← Complex.ofReal_div, excludedResidue, removedPrimeIdeals, prod_image hi.injOn,
    zetaWW, div_eq_mul_inv, ← prod_inv_distrib]
  simp only [inv_inv, one_div]

variable (E : Finset (FinitePlace F)) (ψ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (ψ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))

def ttBadAtZero (i : Bool) (w : E) : ℂ :=
  (Real.sqrt ‖finiteDelta E ψ L w.val‖ : ℂ) *
    ∫ y, mixedOriginal w.val (L w.val w.property)
      (mixedMatrix y⁻¹ (if i then some 0 else none) 0) ∂(L w.val w.property).P.ν

theorem tt_bad_at_zero (h : ∀ w ∉ E, localExponent 𝔇 w = 0) (i : Bool) :
    (∏ w : E, ttBadAtZero E ψ L i w) =
      (Real.sqrt (absDiscWW F) : ℂ) * mixedBProduct E ψ L i := by
  unfold ttBadAtZero mixedBProduct
  rw [prod_mul_distrib, ← Complex.ofReal_prod]
  apply congrArg (fun x : ℝ => (x : ℂ) * mixedBProduct E ψ L i)
  rw [← exceptional_norm E h (different_norm_discriminant F)]
  rw [← prod_attach E]
  apply (sq_eq_sq₀ (prod_nonneg fun _ _ => Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [← prod_pow, Real.sq_sqrt (prod_nonneg fun _ _ => by positivity)]
  exact prod_congr rfl fun w _ => by
    rw [Real.sq_sqrt (norm_nonneg _), finiteDelta_norm E ψ L h]

def ttBadMellin (U : Bool → Bool → E → ℂ → ℂ) (i j : Bool) (s : ℂ) :=
  ∏ w, U i j w s

theorem tt_bad_jet (h : ∀ w ∉ E, localExponent 𝔇 w = 0)
    (U : Bool → Bool → E → ℂ → ℂ)
    (hd : ∀ i j w, DifferentiableAt ℂ (U i j w) 0)
    (hu : ∀ i j w, U i j w 0 = ttBadAtZero E ψ L i w) (i j : Bool) :
    ∃ b : ℂ, HasDerivAt (ttBadMellin E U i j) ((Real.sqrt (absDiscWW F) : ℂ) * b) 0 ∧
      ttBadMellin E U i j 0 = (Real.sqrt (absDiscWW F) : ℂ) * mixedBProduct E ψ L i := by
  have hD := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le (disc_bound F))).ne'
  refine ⟨deriv (ttBadMellin E U i j) 0 / (Real.sqrt (absDiscWW F) : ℂ), ?_, ?_⟩
  · rw [mul_div_cancel₀ _ hD]
    exact (DifferentiableAt.finset_prod (u := univ) (f := U i j)
      fun w _ => hd i j w).hasDerivAt
  · simp only [ttBadMellin, hu, tt_bad_at_zero E ψ L h]

/-- A common spectral division on the paired numerator for one cell. -/
def ttLaurentPair (n l : V → ℕ) (Z R Q H G : ℂ → ℂ) (s : ℂ) : ℂ :=
  (Z s * R s * Q s * (H s + G s) / s -
    Z 0 * R 0 * Q 0 * (H 0 + G 0) / s) /
    ((spectralDen E n * spectralGamma l ^ 2 : ℝ) : ℂ)

theorem tt_laurent_pair (n l : V → ℕ) (Z R Q H G : ℂ → ℂ) (s : ℂ) :
    let D : ℂ := Real.sqrt (absDiscWW F)
    let A : ℂ := ((∏ v, projMass (n v)) * spectralGamma l ^ 2 : ℝ)
    ttLaurentPair E n l Z R Q H G s =
      ttMellinFinite Z R Q H D (zetaWW E) A s + ttMellinFinite Z R Q G D (zetaWW E) A s := by
  simp only [ttLaurentPair, ttMellinFinite, spectralDen, Complex.ofReal_mul, mul_assoc]
  rw [← add_div]
  apply congrArg (fun x : ℂ => x / _)
  simp only [mul_add, add_div]
  exact (sub_add_sub_comm _ _ _ _).symm

/-- One uniform bound for all weights. Once the weight is chosen, the same
complex coefficient works simultaneously for all cutoff parameters and
all integral ideals away from E, including the unit ideal. -/
theorem tt_uniform_laurent (h : ∀ w ∉ E, localExponent 𝔇 w = 0)
    (U : Bool → Bool → E → ℂ → ℂ)
    (hd : ∀ i j w, DifferentiableAt ℂ (U i j w) 0)
    (hu : ∀ i j w, U i j w 0 = ttBadAtZero E ψ L i w)
    (Z : ℂ → ℂ) (κ : ℝ) (hk : 0 < κ) (hz : Z 0 = κ) (hZ : DifferentiableAt ℂ Z 0) :
    ∃ M : ℝ, ∀ n l : V → ℕ, (∀ v, 3 ≤ n v) → (∀ v, n v + 1 = l v + l v) →
      ∃ C : ℂ, ‖C‖ ≤ M ∧ ∀ X : ℝ, ∀ a ∈ awayIdeals (mixedPrimeSet E) X,
        let Q := ttDivisorMellin (mixedPrimeSet E) X a
        let t := (tau (heckeExponents (S := mixedPrimeSet E) (K := X) a) : ℂ)
        let K := ∏ v, 2 * (l v : ℝ)
        let B := mixedBProduct E ψ L false + archPhase n * mixedBProduct E ψ L true
        Tendsto (fun s =>
          ttLaurentPair E n l Z (ttGammaMellin n l 1) Q
            (ttBadMellin E U false false) (ttBadMellin E U false true) s +
          ttLaurentPair E n l Z (ttGammaMellin n l (archPhase n)) Q
            (ttBadMellin E U true false) (ttBadMellin E U true true) s)
          (𝓝[≠] 0) (𝓝 (2 * (excludedResidue (removedPrimeIdeals E) κ : ℂ) *
            (t / Real.sqrt (Ideal.absNorm a)) *
            (B * ((Real.log K : ℂ) - (Real.log (Ideal.absNorm a) : ℂ) / 2) + C))) := by
  obtain ⟨b,hb,hb0⟩ := tt_bad_jet E ψ L h U hd hu false false
  obtain ⟨c,hc,hc0⟩ := tt_bad_jet E ψ L h U hd hu false true
  obtain ⟨d,hd',hd0⟩ := tt_bad_jet E ψ L h U hd hu true false
  obtain ⟨f,hf,hf0⟩ := tt_bad_jet E ψ L h U hd hu true true
  let z := deriv Z 0 / Z 0
  have hzn : Z 0 ≠ 0 := by rw [hz]; exact Complex.ofReal_ne_zero.mpr hk.ne'
  have hz' : HasDerivAt Z (Z 0 * z) 0 := by
    rw [show Z 0 * z = deriv Z 0 from mul_div_cancel₀ _ hzn]
    exact hZ.hasDerivAt
  let B := mixedBProduct E ψ L false
  let W := mixedBProduct E ψ L true
  let R := Fintype.card V * ttGammaCost
  refine ⟨((‖z‖ + R) * ‖B‖ + (‖b‖ + ‖c‖) / 2) +
    ((‖z‖ + R) * ‖W‖ + (‖d‖ + ‖f‖) / 2), ?_⟩
  intro n l hn he
  have hl : ∀ v, 0 < l v := fun v => by have := he v; omega
  have hε : ‖archPhase n‖ = 1 := by simp [archPhase, norm_prod]
  have herr := tt_gamma_error_bound l hl
  refine ⟨ttCellOffset 1 B z (ttGammaError l) b c +
    ttCellOffset (archPhase n) W z (ttGammaError l) d f, ?_, ?_⟩
  · refine (norm_add_le _ _).trans ?_
    simpa only [norm_one, hε, one_mul] using add_le_add
      (tt_cell_offset_bound 1 B z _ b c herr)
      (tt_cell_offset_bound (archPhase n) W z _ d f herr)
  intro X a ha
  have hD := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le (disc_bound F))).ne'
  have hS := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (zeta_bound E)).ne'
  have hm : 0 < ∏ v, projMass (n v) := by
    refine prod_pos fun v _ => ?_
    have hv : 0 < n v := by have := hn v; omega
    unfold projMass
    positivity
  have hA := Complex.ofReal_ne_zero.mpr (mul_pos hm
    (pow_pos (spectralGamma_pos l hl) 2)).ne'
  have r0 := tt_gamma_mellin_zero n l hl he 1
  rw [mul_one] at r0
  have p0 := tt_divisor_mellin_zero ha
  rw [Complex.ofReal_div] at p0
  have ht := (tt_singular_constant hD hS hA hz'
    (tt_gamma_mellin_deriv n l hl 1) r0
    (tt_gamma_mellin_deriv n l hl (archPhase n)) (tt_gamma_mellin_zero n l hl he _)
    herr herr hε (tt_divisor_mellin_deriv ha) p0 hb hb0 hc hc0 hd' hd0 hf hf0).2
  rw [hz, tt_deleted_residue] at ht
  simp only [tt_laurent_pair]
  exact ht


end QuadraticTwists.Hilbert.Hecke
