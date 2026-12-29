import HilbertPacketSeries
import HilbertSpectralJoint

/-! §24. Integrate the series for the original group test.
The linewise coefficient input is the conclusion of F65. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped InnerProductSpace ComplexConjugate Classical
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
  localMeas localBorel localProper hHaar finiteGroupTop
variable {F ι β X : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    [Fintype β] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {S : Set (Ideal (𝓞 F))} {K : ℝ} (I : Ideal (𝓞 F)) {xParam : ι → Places S K → ℝ}
    {ν : InfinitePlace F → Measure RealPGL} [∀ j, (ν j).IsHaarMeasure]
    {n : InfinitePlace F → ℕ} (hn : ∀ j, 3 ≤ n j) (even : ∀ j, Even (n j+1))
    (kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (ν j))
    {A : TraceLevels E τ L component l}
    (mass : ∀ w : E, (L w.val w.property).D.μ ((A.family w).levels 0) = 1)
    (bad : ∀ w : FinitePlace F, w ∈ E ↔ w.maximalIdeal.asIdeal ∈ S)
    {emb : X →ₗᵢ[ℂ] Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)}
    {P : PacketModel E τ L component l (heckeExponents I) xParam ν n
      (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν))}
    (Q : PacketSpace P A emb)
    (basis : OrthonormalBasis β ℂ X) (op : X →ₗ[ℂ] X)
    (right : TraceConvolution (finitePGLHaar F) ν
      (finitePGLTest (heckeExponents (S:=S) (K:=K) I) E (originalTests E τ L)) n even
      (P.operator even kl))
    (action : ∀ y, P.operator even kl (emb y) = emb (op y))
    (kill : ∀ w, (∀ y, ⟪emb y,w⟫_ℂ = 0) → P.operator even kl w = 0)
    (evalAt : TraceQuotient F → X →ₗ[ℂ] ℂ)
    (rep : ∀ y, ∀ᵐ z ∂traceVolume (finitePGLHaar F) ν, emb y z = evalAt z y)
    (evalCont : ∀ y, Continuous (fun z => evalAt z y))

include hn basis right kill rep evalCont
local notation "r₀" => heckeExponents (S:=S) (K:=K) I

variable [MeasurableSpace (mellinClass F)]
    (ψ : AdeleRing (𝓞 F) F → ℂ) (μ : Measure (AdeleRing (𝓞 F) F))
    [μ.IsAddHaarMeasure] [μ.Regular] (s : Set (AdeleRing (𝓞 F) F))
    (dm : Measure (mellinClass F)) [SFinite dm]
    (b : InfinitePlace F → ℕ) (C : ι → ℂ)
set_option maxHeartbeats 1200000

theorem packetDivisions (weights : ∀ j, n j + 1 = 2 * b j)
    (v : InfinitePlace F)
    (hc : ∀ w, BallConductor (F:=F) w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (hbad : ∀ w ∉ E, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    (hpψ : ∀ b : F, ψ (algebraMap F (AdeleRing (𝓞 F) F) b) = 1)
    (productψ : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) *
      ∏ j, charOne (archCoord j (y.1 j)))
    (axis : IsAddFundamentalDomain F s μ) (vol : (μ.restrict s).real Set.univ = 1)
    (it : ∀ i ∈ l, Integrable (fun y => (fun (i : ι) (z : TraceQuotient F) => evalAt z ((Q.toTraceTensor even kl op mass bad action).line i)) i (mellinPoint (F:=F) y)) dm)
    (hC : ∀ i ∈ l, conj (C i) = C i)
    (pair : ∀ i ∈ l, ∃! r : ℂ,
      (∫ x in s, conj (ψ x) * (fun (i : ι) (z : TraceQuotient F) => evalAt z ((Q.toTraceTensor even kl op mass bad action).line i)) i (traceAxis E τ L x) ∂μ) = r * (spectralExp F : ℂ) ∧
      (∫ y, (fun (i : ι) (z : TraceQuotient F) => evalAt z ((Q.toTraceTensor even kl op mass bad action).line i)) i (mellinPoint (F:=F) y) ∂dm) = r * (spectralGamma b : ℂ) * C i) :
    ∃ ρ : ι → ℂ,
      (∀ i ∈ l, (∫ x in s, conj (ψ x) * (fun (i : ι) (z : TraceQuotient F) => evalAt z ((Q.toTraceTensor even kl op mass bad action).line i)) i (traceAxis E τ L x) ∂μ) =
        ρ i * (spectralExp F : ℂ)) ∧
      traceDivisions E n l
        (fun i => ((∏ w ∈ E, if hw : w ∈ E then (L w hw).B.A (component w hw i) else 1 : ℝ) : ℂ))
        (fun i => (Primes.basis r₀ (xParam i) : ℂ))
        (packetSeries (wwGroupTest E τ L r₀ n even)) τ L ψ μ s dm b C ρ := by
  have hb (j : InfinitePlace F) : 0 < b j := by
    have hw := weights j
    omega
  exact spectralJoint E n l
    (fun i => ((∏ w ∈ E, if hw : w ∈ E then (L w hw).B.A (component w hw i) else 1 : ℝ) : ℂ))
    (fun i => (Primes.basis r₀ (xParam i) : ℂ))
    (packetSeries (wwGroupTest E τ L r₀ n even)) τ L ψ μ s dm b C hn hb (fun (i : ι) (z : TraceQuotient F) => evalAt z ((Q.toTraceTensor even kl op mass bad action).line i))
    (fun i => evalCont ((Q.toTraceTensor even kl op mass bad action).line i))
    (packetSeries_expansion I hn even kl mass bad Q basis op right action kill evalAt rep evalCont)
    v hc hbad hpψ productψ axis vol it hC pair

end QuadraticTwists.Hilbert.Hecke
