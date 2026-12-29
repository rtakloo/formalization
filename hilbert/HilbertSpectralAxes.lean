import HilbertSpectralIntegral

/-! §24. Restrict the pointwise spectral expansion to the actual
period axes before integration. The mixed pairing uses the torus
in the first variable and the conjugated Whittaker period in the second. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter
open scoped Classical ComplexConjugate
attribute [local instance] adelicMeas adelicBorel
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000
variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (E : Finset (FinitePlace F)) (n : InfinitePlace F → ℕ) (hn : ∀ v, 3 ≤ n v)
    (I : Finset ι) (ρ A lam : ι → ℂ) (φ : ι → TraceQuotient F → ℂ)
    (K : TraceQuotient F → TraceQuotient F → ℂ)
    (hk : ∀ x y, K x y = ∑ i ∈ I, A i * lam i * (φ i x * conj (φ i y)))
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (ψ : AdeleRing (𝓞 F) F → ℂ) (μ : Measure (AdeleRing (𝓞 F) F))
    (s : Set (AdeleRing (𝓞 F) F)) [SFinite (μ.restrict s)]
    (iw : ∀ i ∈ I, Integrable (fun x => conj (ψ x) * φ i (traceAxis E τ L x)) (μ.restrict s))
    (hW : ∀ i ∈ I, (∫ x in s, conj (ψ x) * φ i (traceAxis E τ L x) ∂μ) =
      ρ i * (spectralExp F : ℂ))

local notation "U" => AdeleRing (𝓞 F) F

def spectralAxisWW (z : U × U) : ℂ :=
  conj (ψ z.1) * ψ z.2 * K (traceAxis E τ L z.1) (traceAxis E τ L z.2)

def spectralAxisTW (z : mellinClass F × U) : ℂ :=
  ψ z.2 * K (mellinPoint (F:=F) z.1) (traceAxis E τ L z.2)

def spectralAxisTT (z : mellinClass F × mellinClass F) : ℂ :=
  K (mellinPoint (F:=F) z.1) (mellinPoint (F:=F) z.2)

include hn hk iw hW in
theorem spectralAxes_WW :
    Integrable (spectralAxisWW E K τ L ψ) ((μ.restrict s).prod (μ.restrict s)) ∧
    (∫ z, spectralAxisWW E K τ L ψ z ∂(μ.restrict s).prod (μ.restrict s)) /
      (↑(spectralDen E n * spectralExp F ^ 2) : ℂ) = spectralSum E n I ρ A lam := by
  have h := spectralIntegral_weighted (μ.restrict s) (μ.restrict s) I A lam
    (fun i x => φ i (traceAxis E τ L x)) (fun i y => φ i (traceAxis E τ L y))
    (fun z => K (traceAxis E τ L z.1) (traceAxis E τ L z.2))
    (fun x => conj (ψ x)) (fun y => conj (ψ y)) iw iw
    (Eventually.of_forall fun z => hk _ _)
  simp only [starRingEnd_self_apply] at h
  unfold spectralAxisWW
  refine ⟨h.1,?_⟩
  rw [h.2]
  exact spectralPair_WW E n hn I ρ A lam _ hW

variable (l : InfinitePlace F → ℕ) (hl : ∀ v, 0 < l v)
    [MeasurableSpace (mellinClass F)] (dm : Measure (mellinClass F)) [SFinite dm]
    (C : ι → ℂ)
    (it : ∀ i ∈ I, Integrable (fun y => φ i (mellinPoint (F:=F) y)) dm)
    (hT : ∀ i ∈ I, (∫ y, φ i (mellinPoint (F:=F) y) ∂dm) =
      ρ i * (spectralGamma l : ℂ) * C i)

include hn hk iw hW hl it hT in
theorem spectralAxes_TW :
    Integrable (spectralAxisTW E K τ L ψ) (dm.prod (μ.restrict s)) ∧
    (∫ z, spectralAxisTW E K τ L ψ z ∂dm.prod (μ.restrict s)) /
      (↑(spectralDen E n * spectralGamma l * spectralExp F) : ℂ) =
        spectralSum E n I ρ A (fun i => lam i * C i) := by
  have h := spectralIntegral_weighted dm (μ.restrict s) I A lam
    (fun i y => φ i (mellinPoint (F:=F) y)) (fun i x => φ i (traceAxis E τ L x))
    (fun z => K (mellinPoint (F:=F) z.1) (traceAxis E τ L z.2))
    (fun _ => 1) (fun x => conj (ψ x)) (by simpa only [one_mul] using it) iw
    (Eventually.of_forall fun z => hk _ _)
  simp only [starRingEnd_self_apply,one_mul] at h
  unfold spectralAxisTW
  refine ⟨h.1,?_⟩
  rw [h.2]
  exact spectralPair_TW E n hn l hl I ρ A lam _ _ C hW hT

include hn hk hl it hT in
theorem spectralAxes_TT (hC : ∀ i ∈ I, conj (C i) = C i) :
    Integrable (spectralAxisTT K) (dm.prod dm) ∧
    (∫ z, spectralAxisTT K z ∂dm.prod dm) /
      (↑(spectralDen E n * spectralGamma l ^ 2) : ℂ) =
        spectralSum E n I ρ A (fun i => lam i * C i ^ 2) := by
  have h := spectralIntegral dm dm I A lam
    (fun i x => φ i (mellinPoint (F:=F) x)) (fun i y => φ i (mellinPoint (F:=F) y))
    (spectralAxisTT K) it it (Eventually.of_forall fun z => hk _ _)
  refine ⟨h.1,?_⟩
  rw [h.2]
  exact spectralPair_TT E n hn l hl I ρ A lam _ C hT hC

end QuadraticTwists.Hilbert.Hecke
