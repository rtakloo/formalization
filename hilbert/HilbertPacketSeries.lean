import HilbertPacketLines

/-! §24. Choose lifts to define the group sum on the quotient.
The packet kernel expansion proves convergence to this same value
at every representative of the two points. -/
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

def packetSeries {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (f : TraceGroup F → ℂ) (x y : TraceQuotient F) : ℂ :=
  let a := (leftProjection_surj (diagonalPGL F).range x).choose
  let b := (leftProjection_surj (diagonalPGL F).range y).choose
  ∑' γ : (diagonalPGL F).range, f (a⁻¹ * (γ.val * b))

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

theorem packetSeries_expansion (x y : TraceQuotient F) :
    let vec := (Q.toTraceTensor even kl op mass bad action).line
    let B := fun i => ∏ w ∈ E, if hw : w ∈ E then (L w hw).B.A (component w hw i) else 1
    packetSeries (wwGroupTest E τ L r₀ n even) x y =
      ∑ i ∈ l, (B i : ℂ) * (Primes.basis r₀ (xParam i) : ℂ) *
        (evalAt x (vec i) * conj (evalAt y (vec i))) := by
  have h := packet_kernel_all I hn even kl mass bad Q basis op right action kill evalAt rep evalCont
    (leftProjection_surj (diagonalPGL F).range x).choose
    (leftProjection_surj (diagonalPGL F).range y).choose
  dsimp only at h
  rw [(leftProjection_surj (diagonalPGL F).range x).choose_spec,
    (leftProjection_surj (diagonalPGL F).range y).choose_spec] at h
  simpa only [Complex.ofReal_mul] using h.tsum_eq

include mass bad Q action in
theorem packetSeries_hasSum (a b : TraceGroup F) :
    HasSum (fun γ : (diagonalPGL F).range => wwGroupTest E τ L r₀ n even (a⁻¹ * (γ.val * b)))
      (packetSeries (wwGroupTest E τ L r₀ n even)
        (leftProjection (diagonalPGL F).range a) (leftProjection (diagonalPGL F).range b)) := by
  rw [packetSeries_expansion I hn even kl mass bad Q basis op right action kill evalAt rep evalCont]
  simpa only [Complex.ofReal_mul] using
    packet_kernel_all I hn even kl mass bad Q basis op right action kill evalAt rep evalCont a b

end QuadraticTwists.Hilbert.Hecke
