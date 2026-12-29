import HilbertKLSeries
import HilbertSpectralJoint

/-! §24. Apply the three spectral divisions to every Hecke ideal
using the fixed zero-power shell vectors and a common coefficient.
The geometric estimates for the mixed and torus integrals remain
separate from these identities. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped ComplexConjugate Classical ENNReal
variable {ι F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F
attribute [local instance] adelicMeas adelicBorel fieldMeas localMeas localBorel
  localProper hHaar

attribute [local instance] addA axisAction axisConst axisMeas axisInv
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 9000000 in
theorem kl_divisions (v : V)
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j)
    (even : ∀ j, Even (n j + 1))
    {K : ℝ}
    {S : Set (Ideal (𝓞 F))} (bad : Finset (FinitePlace F))
    (bad_eq : ∀ w : FinitePlace F, w ∈ bad ↔ w.maximalIdeal.asIdeal ∈ S)
    (μ : Measure U) [μ.IsAddHaarMeasure] [μ.Regular]
    (s : Set U)
    (axis : IsAddFundamentalDomain F s μ)
    (vol : (μ.restrict s).real Set.univ = 1)
    (l : Finset ι) [MeasurableSpace (mellinClass F)] (dm : Measure (mellinClass F))
    [SFinite dm] (Zcentral ρ : ι → ℂ)
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (hc : ∀ w, BallConductor (F:=F) w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (data : ∀ w ∈ bad, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (component : ∀ w (hw : w ∈ bad), ι → (data w hw).D.Ω)
    {sat : ι → Places S K → ℝ}
    {η : InfinitePlace F → Measure RealPGL} [∀ j, (η j).IsHaarMeasure]
    (kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (η j))
    {levels : TraceLevels bad τ data component l}
    (hMass : ∀ w : bad, (data w.val w.property).D.μ ((levels.family w).levels 0) = 1)
    {P : PacketModel bad τ data component l (fun _ => 0) sat η n
      (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
    (powers : P.AllPowers)
    (regular : P.ρ = traceRight (finitePGLHaar F) η)
    (support : levels.wwLevel.FullSupport)
    {cusp : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
    (law : KLOperatorLaw η cusp n even)
    (low : ∀ i u, P.fixedVector levels i u ∈ cusp)
    (exhaust : KLFixed η cusp (wwLevelIdeal bad levels.R) ≤ P.fixedSpan levels)
    (dim : FiniteDimensional ℂ ↥(KLFixed η cusp (wwLevelIdeal bad levels.R)))
    (reps : ContinuousReps (KLFixed η cusp (wwLevelIdeal bad levels.R)))
    (hbad : ∀ w ∉ bad, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    (ψ : U → ℂ)
    (hpψ : ∀ b : F, ψ (algebraMap F U b) = 1)
    (productψ : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) * ∏ j, charOne (archCoord j (y.1 j))) :
    let vec := P.shellIn levels regular (fun w => (bad_eq w).mp) low
    let evalAt := evaluation (KLFixed η cusp (wwLevelIdeal bad levels.R)) reps
    let φ := fun i y => evalAt y (vec i)
    let half := fun j => (n j + 1) / 2
    let A := fun i => ∏ w ∈ bad, if hw : w ∈ bad then (data w hw).B.A (component w hw i) else 1
    (∀ i ∈ l, (∫ x in s, conj (ψ x) * φ i (traceAxis bad τ data x) ∂μ) =
      ρ i * (spectralExp F : ℂ)) →
    (∀ i ∈ l, (∫ y, φ i (mellinPoint (F:=F) y) ∂dm) =
      ρ i * (spectralGamma half : ℂ) * Zcentral i) →
    (∀ i ∈ l, Integrable (fun y => φ i (mellinPoint (F:=F) y)) dm) →
    (∀ i ∈ l, conj (Zcentral i) = Zcentral i) →
    ∀ I : Ideal (𝓞 F),
    let r := heckeExponents (S:=S) (K:=K) I
    let lam := fun i => Primes.basis r (sat i)
    traceDivisions bad n l (fun i => (A i : ℂ)) (fun i => (lam i : ℂ))
      (packetSeries (wwGroupTest bad τ data r n even)) τ data ψ μ s dm half Zcentral ρ := by
  intro vec evalAt φ half A hW hT it hC
  have hl (j : V) : 0 < half j := by
    change 0 < (n j + 1) / 2
    have := hn j
    omega
  letI : IsFiniteMeasure (μ.restrict s) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,volume_one_iff.mp vol]
    exact ENNReal.one_lt_top⟩
  have iw (i : ι) (_ : i ∈ l) :=
    twisted_axis_integrable v bad τ data hc hbad ψ hpψ productψ μ s axis vol (φ i)
      (evaluation_cont (KLFixed η cusp (wwLevelIdeal bad levels.R)) reps (vec i))
  intro I r lam
  let kern := packetSeries (wwGroupTest bad τ data r n even)
  let B := fun i => (A i : ℂ)
  let eigen := fun i => (lam i : ℂ)
  have hk (x y : TraceQuotient F) :
      kern x y = ∑ i ∈ l, B i * eigen i * (φ i x * conj (φ i y)) :=
    kl_series (P:=P) (A:=levels) I hn even kl hMass bad_eq powers regular support law low
      exhaust dim reps x y
  exact ⟨spectralAxes_WW bad n hn l ρ B eigen φ kern hk τ data ψ μ s iw hW,
    spectralAxes_TW bad n hn l ρ B eigen φ kern hk τ data ψ μ s iw hW half hl dm Zcentral it hT,
    spectralAxes_TT bad n hn l ρ B eigen φ kern hk half hl dm Zcentral it hT hC⟩

end QuadraticTwists.Hilbert.Hecke
