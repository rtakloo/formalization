import HilbertArithmeticVolume
import HilbertTraceKernel

/-! §24. Conditional kernel identity on the actual arithmetic quotient.
The operator is given on compact indicators by the group integral.
Its action on the invariant summand and annihilation on the orthogonal
complement are still inputs, as is the real integrability theorem. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped InnerProductSpace ComplexConjugate
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    (μ : Measure (FinitePGL F)) (ν : InfinitePlace F → Measure RealPGL)
    [μ.IsHaarMeasure] [∀ j, (ν j).IsHaarMeasure]

local notation "Λ" => MonoidHom.range (diagonalPGL F)
local notation "q" => leftProjection Λ
local notation "Ω" => traceVolume μ ν

def TraceConvolution (f : FinitePGL F → ℂ)
    (n : InfinitePlace F → ℕ) (even : ∀ j, Even (n j+1))
    (R : Lp ℂ 2 Ω →ₗ[ℂ] Lp ℂ 2 Ω) : Prop :=
  ∀ (s : Set (TraceQuotient F)) (ht : IsCompact s),
    ∀ᵐ x ∂(μ.prod (Measure.pi ν)).restrict (leftDomain Λ),
    R (indicatorConstLp 2 ht.measurableSet (ht.measure_lt_top (μ := Ω)).ne (1 : ℂ)) (q x) =
      ∫ g, productTest f n even g * s.indicator (fun _ => (1 : ℂ)) (q (x * g))
        ∂μ.prod (Measure.pi ν)

theorem arithmetic_expansion
    {β X : Type} [Fintype β] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (f : FinitePGL F → ℂ) (hf : Continuous f) (hs : HasCompactSupport f)
    (n : InfinitePlace F → ℕ) (hn : ∀ j, 3 ≤ n j) (even : ∀ j, Even (n j+1))
    (kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (ν j))
    (R : Lp ℂ 2 Ω →ₗ[ℂ] Lp ℂ 2 Ω)
    (right : TraceConvolution μ ν f n even R)
    (emb : X →ₗᵢ[ℂ] Lp ℂ 2 Ω) (basis : OrthonormalBasis β ℂ X) (op : X →ₗ[ℂ] X)
    (action : ∀ v, R (emb v) = emb (op v))
    (kill : ∀ w, (∀ v, ⟪emb v, w⟫_ℂ = 0) → R w = 0)
    (evalAt : TraceQuotient F → X →ₗ[ℂ] ℂ)
    (rep : ∀ v, ∀ᵐ y ∂Ω, emb v y = evalAt y v)
    (evalCont : ∀ v, Continuous (fun y => evalAt y v))
    (x y : TraceGroup F) :
    HasSum (fun γ : Λ => productTest f n even (x⁻¹ * (γ.val * y)))
      (finiteBasisKernel basis op evalAt (q x,q y)) := by
  exact product_expansion (μ:=μ) (ν:=ν) (Γ:=Λ) (f:=f) (ω:=Ω)
    (leftDomain_fundamental Λ (μ.prod (Measure.pi ν)))
    (leftVolume_preserving Λ (μ.prod (Measure.pi ν)))
    (leftProjection_surj Λ) (leftProjection_cont Λ) (leftProjection_open Λ)
    (leftProjection_fiber Λ) hf hs n hn even kl R right emb basis op action kill
    evalAt rep evalCont x y

end QuadraticTwists.Hilbert.Hecke
