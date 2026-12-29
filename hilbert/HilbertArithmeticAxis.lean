import HilbertArithmeticExpansion
import HilbertAxisKernel

/-! §24. Kernel on the two translated unipotent coordinates. These
identities are pointwise, prior to integration against the Fourier
characters. The product test uses the original packet, and the Euler
term uses the conjugated packet. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped InnerProductSpace ComplexConjugate Classical
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))

local notation "U" => AdeleRing (𝓞 F) F

def traceAxis (b : U) : TraceQuotient F :=
  leftProjection (diagonalPGL F).range (translatedAxis E τ L b)

variable [Countable F] (S : Set (Ideal (𝓞 F))) (K : ℝ) (I : Ideal (𝓞 F))
    (μ : Measure (FinitePGL F)) (ν : InfinitePlace F → Measure RealPGL)
    [μ.IsHaarMeasure] [∀ j, (ν j).IsHaarMeasure]

local notation "Ω" => traceVolume μ ν
local notation "r₀" => heckeExponents (S:=S) (K:=K) I

theorem arithmetic_axis
    {β X : Type} [Fintype β] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (n : InfinitePlace F → ℕ) (hn : ∀ j, 3 ≤ n j) (even : ∀ j, Even (n j+1))
    (kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (ν j))
    (R : Lp ℂ 2 Ω →ₗ[ℂ] Lp ℂ 2 Ω)
    (right : TraceConvolution μ ν (finitePGLTest r₀ E (originalTests E τ L)) n even R)
    (emb : X →ₗᵢ[ℂ] Lp ℂ 2 Ω) (basis : OrthonormalBasis β ℂ X) (op : X →ₗ[ℂ] X)
    (action : ∀ v, R (emb v) = emb (op v))
    (kill : ∀ w, (∀ v, ⟪emb v, w⟫_ℂ = 0) → R w = 0)
    (evalAt : TraceQuotient F → X →ₗ[ℂ] ℂ)
    (rep : ∀ v, ∀ᵐ y ∂Ω, emb v y = evalAt y v)
    (evalCont : ∀ v, Continuous (fun y => evalAt y v))
    (z : U × U) :
    HasSum (geometricTerm (eulerTest n r₀ E (traceTests E τ L))
      (euler_scalar n even r₀ E (traceTests E τ L)) z)
      (finiteBasisKernel basis op evalAt (traceAxis E τ L z.1,traceAxis E τ L z.2)) := by
  have hf := finite_pgl_regular r₀ E (originalTests E τ L)
  apply (axis_hasSum_iff E τ L S K I n even z _).mp
  exact arithmetic_expansion μ ν _ hf.1 hf.2 n hn even kl R right emb basis op action kill
    evalAt rep evalCont (translatedAxis E τ L z.1) (translatedAxis E τ L z.2)

theorem arithmetic_comparison
    {β X : Type} [Fintype β] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (n : InfinitePlace F → ℕ) (hn : ∀ j, 3 ≤ n j) (even : ∀ j, Even (n j+1))
    (kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (ν j))
    (R : Lp ℂ 2 Ω →ₗ[ℂ] Lp ℂ 2 Ω)
    (right : TraceConvolution μ ν (finitePGLTest r₀ E (originalTests E τ L)) n even R)
    (emb : X →ₗᵢ[ℂ] Lp ℂ 2 Ω) (basis : OrthonormalBasis β ℂ X) (op : X →ₗ[ℂ] X)
    (action : ∀ v, R (emb v) = emb (op v))
    (kill : ∀ w, (∀ v, ⟪emb v, w⟫_ℂ = 0) → R w = 0)
    (evalAt : TraceQuotient F → X →ₗ[ℂ] ℂ)
    (rep : ∀ v, ∀ᵐ y ∂Ω, emb v y = evalAt y v)
    (evalCont : ∀ v, Continuous (fun y => evalAt y v))
    (z : U × U) :
    finiteBasisKernel basis op evalAt (traceAxis E τ L z.1,traceAxis E τ L z.2) =
      ∑' g, geometricTerm (eulerTest n r₀ E (traceTests E τ L))
        (euler_scalar n even r₀ E (traceTests E τ L)) z g :=
  (arithmetic_axis E τ L S K I μ ν n hn even kl R right emb basis op action kill
    evalAt rep evalCont z).tsum_eq.symm

end QuadraticTwists.Hilbert.Hecke
