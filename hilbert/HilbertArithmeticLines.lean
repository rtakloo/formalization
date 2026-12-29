import HilbertArithmeticAxis
import HilbertAwayTensor

/-! §24, equation (kernel). The ideal I fixes both the geometric
exponents and the spherical multipliers. The tensor law for the
same op remains an input, as does the identification of op with
right convolution on the invariant space. -/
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

variable [Countable F] (S : Set (Ideal (𝓞 F))) (K : ℝ) (I : Ideal (𝓞 F))
    (μ : Measure (FinitePGL F)) (ν : InfinitePlace F → Measure RealPGL)
    [μ.IsHaarMeasure] [∀ j, (ν j).IsHaarMeasure]

local notation "ω₀" => traceVolume μ ν
local notation "r₀" => heckeExponents (S:=S) (K:=K) I

attribute [local instance] projMeas projBorel localMeas localBorel localProper hHaar

theorem arithmetic_lines
    {β X : Type} [Fintype β] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (n : InfinitePlace F → ℕ) (hn : ∀ j, 3 ≤ n j) (even : ∀ j, Even (n j+1))
    (kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (ν j))
    (R : Lp ℂ 2 ω₀ →ₗ[ℂ] Lp ℂ 2 ω₀)
    (right : TraceConvolution μ ν (finitePGLTest r₀ E (originalTests E τ L)) n even R)
    (emb : X →ₗᵢ[ℂ] Lp ℂ 2 ω₀) (basis : OrthonormalBasis β ℂ X) (op : X →ₗ[ℂ] X)
    (action : ∀ v, R (emb v) = emb (op v))
    (kill : ∀ w, (∀ v, ⟪emb v, w⟫_ℂ = 0) → R w = 0)
    (evalAt : TraceQuotient F → X →ₗ[ℂ] ℂ)
    (rep : ∀ v, ∀ᵐ y ∂ω₀, emb v y = evalAt y v)
    (evalCont : ∀ v, Continuous (fun y => evalAt y v))
    {ι Z : Type} [MeasurableSpace Z]
    (component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω) (l : Finset ι)
    (levels : TraceLevels E τ L component l)
    (η : ∀ j : Places S K, Measure (ProjectiveAt (goodPlace j)))
    [∀ j, IsFiniteMeasureOnCompacts (η j)]
    (x : ι → Places S K → ℝ) (ξ : Measure Z) [SFinite ξ]
    (T : SphericalTensor (fun v : ↥E => (L v.val v.property).D)
      (fun v => (L v.val v.property).h) (fun v => (L v.val v.property).B)
      (fun i v => component v.val v.property i) l op
      (fun v => (levels.family v).levels (levels.R v)) I η x ξ)
    (z : U × U) :
    letI := away_sfinite η ξ
    let lam := fun i => Primes.basis r₀ (x i)
    let vec := (tensorFromPlaces E τ L component l lam op levels
      (ξ.prod (Measure.pi η)) (sphericalTrace levels T)).line
    let A := fun i => ∏ w ∈ E, if hw : w ∈ E then (L w hw).B.A (component w hw i) else 1
    let point := traceAxis E τ L
    HasSum (geometricTerm (eulerTest n r₀ E (traceTests E τ L))
      (euler_scalar n even r₀ E (traceTests E τ L)) z)
      (∑ i ∈ l, (↑(A i * lam i):ℂ) *
        (evalAt (point z.1) (vec i) * conj (evalAt (point z.2) (vec i)))) := by
  letI := away_sfinite η ξ
  have h := arithmetic_axis E τ L S K I μ ν n hn even kl R right emb basis op action kill
    evalAt rep evalCont z
  rw [finiteBasisKernel_lines basis op evalAt E τ L component l (fun i => Primes.basis r₀ (x i))
    levels (ξ.prod (Measure.pi η)) (sphericalTrace levels T)] at h
  exact h

end QuadraticTwists.Hilbert.Hecke
