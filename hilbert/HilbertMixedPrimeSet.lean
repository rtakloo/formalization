import HilbertMixedGoodProduct
import HilbertMixedMass

/-! §25. Use exactly the exceptional places as excluded prime ideals. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "𝔇" => differentIdeal ℤ (𝓞 F)
variable (E : Finset (FinitePlace F))
set_option maxHeartbeats 750000

def mixedPrimeSet : Set (Ideal (𝓞 F)) := {I | ∃ w ∈ E, w.maximalIdeal.asIdeal = I}

theorem mixed_prime_mem (w : P) : w.maximalIdeal.asIdeal ∈ mixedPrimeSet E ↔ w ∈ E := by
  refine ⟨?_,fun hw => ⟨w,hw,rfl⟩⟩
  rintro ⟨v,hv,h⟩
  exact (FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext h) : v = w) ▸ hv

theorem mixed_different_support (cover : ∀ w : P, w.maximalIdeal.asIdeal ∣ 𝔇 → w ∈ E) :
    ∀ w ∉ E, localExponent 𝔇 w = 0 := by
  intro w hw
  have hd : 𝔇 ≠ 0 := fun h => hw (cover w (by rw [h]; exact dvd_zero _))
  by_contra hn
  exact hw (cover w ((Associates.count_ne_zero_iff_dvd hd w.maximalIdeal.irreducible).mp hn))

theorem mixed_prime_product {K : ℝ} (t : LocalTests F)
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w)) [∀ w, SFinite (ν w)]
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (inv : ∀ w ∉ E, ∀ a : fieldAt w, a ≠ 0 → MeasurePreserving (fun z => a*z) (ν w) (ν w))
    (mass : ∀ w ∉ E, ν w (unitShell w) = 1)
    (hc : ∀ w ∉ E, BallConductor (F:=F) w (τ w) 0)
    (I : Ideal (𝓞 F)) (hl : 1 ≤ (Ideal.absNorm I:ℝ)) (hu : (Ideal.absNorm I:ℝ) ≤ K)
    (cop : ∀ w ∈ E, ¬ w.maximalIdeal.asIdeal ∣ I) (weyl : Bool) :
    (∏ᶠ w, mixedGoodFactor E t ν τ (heckeExponents (S:=mixedPrimeSet E) (K:=K) I) weyl w) =
      (↑((Ideal.absNorm I:ℝ)^(-(1:ℝ)/2)) : ℂ) :=
  mixed_good_product E t ν τ inv mass hc (fun w => (mixed_prime_mem E w).mpr)
    I hl hu (fun w hw => cop w ((mixed_prime_mem E w).mp hw)) weyl

end QuadraticTwists.Hilbert.Hecke
