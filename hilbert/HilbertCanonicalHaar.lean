import HilbertDifferentHaar
import Mathlib.RingTheory.DedekindDomain.Different

/-! §24. Compute the finite exceptional set and volume directly from the
trace different. This does not identify the Fourier transform. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Real Finset
open scoped Classical ENNReal nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
attribute [local instance] adelicMeas adelicBorel localMeas localBorel localProper hHaar pairSigma pairInv

def localExponent (I : Ideal (𝓞 F)) (w : P) : ℕ :=
  (Associates.mk w.maximalIdeal.asIdeal).count (Associates.mk I).factors

theorem ideal_places {I : Ideal (𝓞 F)} (hI : I ≠ 0) :
    ∃ E : Finset P, (∀ w ∉ E, localExponent I w = 0) ∧
      (∏ w ∈ E, w.maximalIdeal.asIdeal ^ localExponent I w) = I := by
  let e : P ≃ HeightOneSpectrum (𝓞 F) := FinitePlace.equivHeightOneSpectrum
  let S := (Ideal.finite_factors hI).toFinset
  have hz (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S) :
      (Associates.mk v.asIdeal).count (Associates.mk I).factors = 0 := by
    by_contra hn
    exact hv ((Ideal.finite_factors hI).mem_toFinset.mpr
      ((Associates.count_ne_zero_iff_dvd hI v.irreducible).mp hn))
  refine ⟨S.map e.symm.toEmbedding, fun w hw => hz (e w) (fun he =>
    hw (mem_map.mpr ⟨e w, he, e.symm_apply_apply w⟩)), ?_⟩
  rw [prod_map]
  have hs : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 F) => v.maxPowDividing I) ⊆ ↑S := by
    intro v hv
    by_contra hn
    exact hv (by change v.maxPowDividing I = 1; rw [HeightOneSpectrum.maxPowDividing, hz v hn, pow_zero])
  apply Eq.trans _ ( (finprod_eq_prod_of_mulSupport_subset _ hs).symm.trans
    (Ideal.finprod_heightOneSpectrum_factorization hI))
  apply prod_congr rfl
  intro v _
  change (e (e.symm v)).maxPowDividing I = _
  rw [e.apply_symm_apply]

theorem trace_different_nonzero (F : Type) [Field F] [NumberField F] :
    differentIdeal ℤ (𝓞 F) ≠ 0 := by
  have h := coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)
  intro he
  rw [he] at h
  exact (inv_ne_zero (FractionalIdeal.dual_ne_zero ℤ ℚ
    (one_ne_zero : (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0))) h.symm

theorem canonical_haar (F : Type) [Field F] [NumberField F] [IsTotallyReal F] [Countable F] :
    ∃ E : Finset (FinitePlace F),
      (∀ w ∉ E, localExponent (differentIdeal ℤ (𝓞 F)) w = 0) ∧
      (∏ w ∈ E, w.maximalIdeal.asIdeal ^ localExponent (differentIdeal ℤ (𝓞 F)) w) = differentIdeal ℤ (𝓞 F) ∧
      ∃ μ : Measure (AdeleRing (𝓞 F) F),
      μ.IsAddHaarMeasure ∧ SigmaFinite μ ∧
      μ (stdBox F) = ENNReal.ofReal (√(Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹ ∧
      ∀ T : Finset (FinitePlace F), E ⊆ T → MeasurePreserving (adeleProj T)
        ((μ.prod μ).restrict ((cylinder T).prod (cylinder T)))
        (weightedHaar (differentScale (localExponent (differentIdeal ℤ (𝓞 F)))) T) := by
  obtain ⟨E,hz,he⟩ := ideal_places (trace_different_nonzero F)
  have hm := different_haar _ E hz
  rw [he] at hm
  exact ⟨E,hz,he,hm⟩

end QuadraticTwists.Hilbert.Hecke
