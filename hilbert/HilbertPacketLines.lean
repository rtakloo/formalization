import HilbertPacketFactor
import HilbertTensorKernel
import HilbertArithmeticAxis

/-! §24, equation (kernel). The ambient operator is the actual group
integral. The right convolution interpretation on indicators, the
invariant space restriction and the complementary vanishing are still
relative inputs. Both formulas use the same finite and real Haar scales. -/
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

variable {F ι β X : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    [Fintype β] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {S : Set (Ideal (𝓞 F))} {K : ℝ} (I : Ideal (𝓞 F)) {x : ι → Places S K → ℝ}
    {ν : InfinitePlace F → Measure RealPGL} [∀ j, (ν j).IsHaarMeasure]
    {n : InfinitePlace F → ℕ} (hn : ∀ j, 3 ≤ n j) (even : ∀ j, Even (n j+1))
    (kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (ν j))
    {A : TraceLevels E τ L component l}
    (mass : ∀ w : E, (L w.val w.property).D.μ ((A.family w).levels 0) = 1)
    (bad : ∀ w : FinitePlace F, w ∈ E ↔ w.maximalIdeal.asIdeal ∈ S)
    {emb : X →ₗᵢ[ℂ] Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)}
    {P : PacketModel E τ L component l (heckeExponents I) x ν n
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

theorem packet_kernel_all (a b : TraceGroup F) :
    let q := leftProjection (diagonalPGL F).range
    let vec := (Q.toTraceTensor even kl op mass bad action).line
    let B := fun i => ∏ w ∈ E, if hw : w ∈ E then (L w hw).B.A (component w hw i) else 1
    HasSum (fun γ : (diagonalPGL F).range => wwGroupTest E τ L r₀ n even (a⁻¹ * (γ.val * b)))
      (∑ i ∈ l, (↑(B i * Primes.basis r₀ (x i)):ℂ) *
        (evalAt (q a) (vec i) * conj (evalAt (q b) (vec i)))) := by
  have hf := finite_pgl_regular r₀ E (originalTests E τ L)
  have h := arithmetic_expansion (finitePGLHaar F) ν _ hf.1 hf.2 n hn even kl
    (P.operator even kl) right emb basis op action kill evalAt rep evalCont a b
  rw [traceTensor_kernel basis op evalAt E τ L component l _
    (Q.toTraceTensor even kl op mass bad action)] at h
  exact h

theorem packet_lines (z : AdeleRing (𝓞 F) F × AdeleRing (𝓞 F) F) :
    let point := traceAxis E τ L
    let vec := (Q.toTraceTensor even kl op mass bad action).line
    let B := fun i => ∏ w ∈ E, if hw : w ∈ E then (L w hw).B.A (component w hw i) else 1
    HasSum (geometricTerm (eulerTest n r₀ E (traceTests E τ L))
      (euler_scalar n even r₀ E (traceTests E τ L)) z)
      (∑ i ∈ l, (↑(B i * Primes.basis r₀ (x i)):ℂ) *
        (evalAt (point z.1) (vec i) * conj (evalAt (point z.2) (vec i)))) := by
  apply (axis_hasSum_iff E τ L S K I n even z _).mp
  exact packet_kernel_all I hn even kl mass bad Q basis op right action kill evalAt rep evalCont
    (translatedAxis E τ L z.1) (translatedAxis E τ L z.2)

end QuadraticTwists.Hilbert.Hecke
