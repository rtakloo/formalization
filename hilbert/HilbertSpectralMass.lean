import HilbertMellinPeriod

/-! §24, v1 lines 5425–5451. The positive spectral masses use the
same coefficient as the Fourier and Mellin identities. Whittaker
injectivity for the cuspidal vector is stated as a relative input.
No assertion of nonvanishing of the central L-value is needed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
variable {F : Type} [Field F] [NumberField F]
    (E : Finset (FinitePlace F)) (n : InfinitePlace F → ℕ)

def spectralDen : ℝ :=
  Real.sqrt (absDiscWW F) * zetaWW E * ∏ v, projMass (n v)

def spectralMass (ρ : ℂ) : ℝ := ‖ρ‖ ^ 2 / spectralDen E n

def spectralSum {ι : Type} (I : Finset ι) (ρ A Y : ι → ℂ) : ℂ :=
  ∑ i ∈ I, (spectralMass E n (ρ i) : ℂ) * A i * Y i

theorem spectralDen_gamma (k : InfinitePlace F → ℕ) (hk : ∀ v, k v = n v + 1) :
    spectralDen E n = Real.sqrt (absDiscWW F) * zetaWW E *
      ∏ v, ((k v : ℝ) - 1) / (4 * Real.pi) *
        ((4 * Real.pi) ^ k v / Real.Gamma (k v)) := by
  unfold spectralDen
  refine congrArg _ (Finset.prod_congr rfl ?_)
  intro v _
  rw [hk,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Real.Gamma_nat_eq_factorial]
  rfl

theorem spectralDen_pos (hn : ∀ v, 3 ≤ n v) : 0 < spectralDen E n :=
  ww_den_pos E n hn

theorem spectralMass_pos (hn : ∀ v, 3 ≤ n v) (ρ : ℂ) (hρ : ρ ≠ 0) :
    0 < spectralMass E n ρ :=
  div_pos (pow_pos (norm_pos_iff.mpr hρ) 2) (spectralDen_pos E n hn)

variable [IsTotallyReal F]
attribute [local instance] adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
  localMeas localBorel localProper hHaar finiteGroupTop
set_option maxHeartbeats 1400000
variable (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (σ : ∀ w (hw : w ∈ E), (L w hw).D.Ω)
    (W : ∀ w : FinitePlace F, LocalPGL (fieldAt w) → ℂ)
    (good : ∀ w ∉ E, ∀ k ∈ unitAt w, W w k = 1)
    (shell : ∀ w (hw : w ∈ E) y (hy : y ≠ 0), W w (shiftAt w y hy) =
      whittakerAt w (L w hw) (σ w hw) ((L w hw).h (σ w hw)) y)
    (ψ : AdeleRing (𝓞 F) F → ℂ) (μ : Measure (AdeleRing (𝓞 F) F))
    (A : Set (AdeleRing (𝓞 F) F)) (φ : TraceQuotient F → ℂ)
    (R : InfinitePlace F → RealPGL → ℂ) (l : InfinitePlace F → ℕ)
    (lowest : ∀ v, R v 1 = lowestWhittaker (l v) 1)
    (hφ : φ ≠ 0)
    (injective : (∀ g : TraceGroup F, whittakerAxis ψ μ A φ g = 0) → φ = 0)
    (eulerian : ∃ r : ℂ, ∀ g : TraceGroup F, whittakerAxis ψ μ A φ g =
        r * ((∏ᶠ w, W w (g.1 w)) * ∏ v, R v (g.2 v)))
    (ρ : ℂ)
    (fourier : (∫ x in A, conj (ψ x) * φ (traceAxis E τ L x) ∂μ) =
        ρ * (Real.exp (-2 * Real.pi * Module.finrank ℚ F) : ℂ))
include good shell lowest hφ injective eulerian fourier

theorem spectralScalar_ne_zero : ρ ≠ 0 := by
  obtain ⟨r,hr⟩ := eulerian
  have he : r = ρ := by
    rw [whittaker_scalar E τ L σ W good shell ψ μ A φ R r hr l lowest,fourier,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))]
  intro h
  apply hφ
  apply injective
  intro g
  rw [hr,he,h,zero_mul]

theorem spectralMass_fourier_pos (hn : ∀ v, 3 ≤ n v) :
    0 < spectralMass E n ρ :=
  spectralMass_pos E n hn ρ
    (spectralScalar_ne_zero E τ L σ W good shell ψ μ A φ R l lowest hφ injective eulerian ρ fourier)

end QuadraticTwists.Hilbert.Hecke
