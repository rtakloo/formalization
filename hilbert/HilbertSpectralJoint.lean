import HilbertSpectralAxes
import HilbertSpectralSelection
import HilbertTwistedAxis

/-! §24. Use the linewise coefficient identities once, for all
three normalized integrals of the same pointwise kernel. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
attribute [local instance] adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
  localMeas localBorel localProper hHaar finiteGroupTop
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [MeasurableSpace (mellinClass F)]
    (E : Finset (FinitePlace F)) (n : InfinitePlace F → ℕ)
    (I : Finset ι) (A lam : ι → ℂ)
    (K : TraceQuotient F → TraceQuotient F → ℂ)
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (ψ : AdeleRing (𝓞 F) F → ℂ) (μ : Measure (AdeleRing (𝓞 F) F))
    (s : Set (AdeleRing (𝓞 F) F)) (dm : Measure (mellinClass F))
    (l : InfinitePlace F → ℕ) (C : ι → ℂ)

def traceDivisions (ρ : ι → ℂ) : Prop :=
  (Integrable (spectralAxisWW E K τ L ψ) ((μ.restrict s).prod (μ.restrict s)) ∧
    (∫ z, spectralAxisWW E K τ L ψ z ∂(μ.restrict s).prod (μ.restrict s)) /
      (↑(spectralDen E n * spectralExp F ^ 2) : ℂ) = spectralSum E n I ρ A lam) ∧
  (Integrable (spectralAxisTW E K τ L ψ) (dm.prod (μ.restrict s)) ∧
    (∫ z, spectralAxisTW E K τ L ψ z ∂dm.prod (μ.restrict s)) /
      (↑(spectralDen E n * spectralGamma l * spectralExp F) : ℂ) =
        spectralSum E n I ρ A (fun i => lam i * C i)) ∧
  (Integrable (spectralAxisTT K) (dm.prod dm) ∧
    (∫ z, spectralAxisTT K z ∂dm.prod dm) /
      (↑(spectralDen E n * spectralGamma l ^ 2) : ℂ) =
        spectralSum E n I ρ A (fun i => lam i * C i ^ 2))

variable [Countable F] [μ.IsAddHaarMeasure] [μ.Regular] [SFinite dm]

theorem spectralJoint (hn : ∀ v, 3 ≤ n v) (hl : ∀ v, 0 < l v)
    (φ : ι → TraceQuotient F → ℂ) (cont : ∀ i, Continuous (φ i))
    (hk : ∀ x y, K x y = ∑ i ∈ I, A i * lam i * (φ i x * conj (φ i y)))
    (v : InfinitePlace F)
    (hc : ∀ w, BallConductor (F:=F) w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (hbad : ∀ w ∉ E, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    (hpψ : ∀ b : F, ψ (algebraMap F (AdeleRing (𝓞 F) F) b) = 1)
    (productψ : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) *
      ∏ j, charOne (archCoord j (y.1 j)))
    (axis : IsAddFundamentalDomain F s μ) (vol : (μ.restrict s).real Set.univ = 1)
    (it : ∀ i ∈ I, Integrable (fun y => φ i (mellinPoint (F:=F) y)) dm)
    (hC : ∀ i ∈ I, conj (C i) = C i)
    (pair : ∀ i ∈ I, ∃! r : ℂ,
      (∫ x in s, conj (ψ x) * φ i (traceAxis E τ L x) ∂μ) = r * (spectralExp F : ℂ) ∧
      (∫ y, φ i (mellinPoint (F:=F) y) ∂dm) = r * (spectralGamma l : ℂ) * C i) :
    ∃ ρ : ι → ℂ,
      (∀ i ∈ I, (∫ x in s, conj (ψ x) * φ i (traceAxis E τ L x) ∂μ) =
        ρ i * (spectralExp F : ℂ)) ∧
      traceDivisions E n I A lam K τ L ψ μ s dm l C ρ := by
  obtain ⟨ρ,⟨_,hw,ht⟩,_⟩ := spectralSelection E τ L ψ μ s dm l I φ C pair
  letI : IsFiniteMeasure (μ.restrict s) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,volume_one_iff.mp vol]
    exact ENNReal.one_lt_top⟩
  have iw (i : ι) (_ : i ∈ I) :=
    twisted_axis_integrable v E τ L hc hbad ψ hpψ productψ μ s axis vol (φ i) (cont i)
  exact ⟨ρ,hw,spectralAxes_WW E n hn I ρ A lam φ K hk τ L ψ μ s iw hw,
    spectralAxes_TW E n hn I ρ A lam φ K hk τ L ψ μ s iw hw l hl dm C it ht,
    spectralAxes_TT E n hn I ρ A lam φ K hk l hl dm C it ht hC⟩

end QuadraticTwists.Hilbert.Hecke
