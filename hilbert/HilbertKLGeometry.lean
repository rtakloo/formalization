import HilbertKLKernel

/-! §24. Identify the continuous basis kernel on both translated
axes, pointwise. The HasSum also ensures that the geometric tsum
is the sum of a convergent family. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped InnerProductSpace ComplexConjugate Classical
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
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
    {P : PacketModel E τ L component l (heckeExponents I) x ν n
      (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν))}
    (regular : P.ρ = traceRight (finitePGLHaar F) ν)
    (support : A.wwLevel.FullSupport)
    {W : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν))}
    (law : KLOperatorLaw ν W n even)
    (low : ∀ i u, P.fixedVector A i u ∈ W)
    (exhaust : KLFixed ν W (wwLevelIdeal E A.R) ≤ P.fixedSpan A)
    (dim : FiniteDimensional ℂ ↥(KLFixed ν W (wwLevelIdeal E A.R)))
    (reps : ContinuousReps (KLFixed ν W (wwLevelIdeal E A.R)))

include hn kl mass bad support law low exhaust dim
local notation "V" => KLFixed ν W (wwLevelIdeal E A.R)
local notation "r₀" => heckeExponents (S:=S) (K:=K) I

theorem kl_geometry (z : AdeleRing (𝓞 F) F × AdeleRing (𝓞 F) F) :
    letI := dim
    let e := (V).subtypeₗᵢ
    let op := P.restrictedOperator even kl regular A.wwLevel support hn law e (subtype_full V)
    let point := traceAxis E τ L
    let basis := stdOrthonormalBasis ℂ ↥V
    let kernel := finiteBasisKernel basis op (evaluation V reps)
    HasSum (geometricTerm (eulerTest n r₀ E (traceTests E τ L))
      (euler_scalar n even r₀ E (traceTests E τ L)) z)
      (kernel (point z.1,point z.2)) := by
  intro e op point basis kernel
  let Q := P.canonicalPacket A regular (fun w => (bad w).mp) low exhaust
  have action := P.restricted_action even kl regular A.wwLevel support hn law e (subtype_full V)
  unfold kernel
  rw [traceTensor_kernel basis op (evaluation V reps) E τ L component l _
    (Q.toTraceTensor even kl op mass bad action)]
  exact kl_lines I hn even kl mass bad regular support law low exhaust dim reps z

end QuadraticTwists.Hilbert.Hecke
