import HilbertRightLines
import HilbertKLShell
import HilbertContinuousReps

/-! §24, equation (kernel). The relative literature inputs include
Knightly–Li (7)–(8), the continuous representatives of Proposition
3.1, finite dimensionality as cited on p. 7 (Harish-Chandra), and
the full operator statement of Proposition 4.1. The fixed space
supplies its own inclusion, orthonormal basis, operator restriction
and simultaneous evaluations. The shell vectors do not use the
operator or its eigenvalues. -/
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

include hn kl mass support law exhaust dim
local notation "V" => KLFixed ν W (wwLevelIdeal E A.R)
local notation "r₀" => heckeExponents (S:=S) (K:=K) I

theorem kl_kernel_all (a b : TraceGroup F) :
    let q := leftProjection (diagonalPGL F).range
    let vec := P.shellIn A regular (fun w => (bad w).mp) low
    let evalAt := evaluation V reps
    let B := fun i => ∏ w ∈ E, if hw : w ∈ E then (L w hw).B.A (component w hw i) else 1
    HasSum (fun γ : (diagonalPGL F).range => wwGroupTest E τ L r₀ n even (a⁻¹ * (γ.val * b)))
      (∑ i ∈ l, (↑(B i * Primes.basis r₀ (x i)):ℂ) *
        (evalAt (q a) (vec i) * conj (evalAt (q b) (vec i)))) := by
  letI := dim
  let Q := P.canonicalPacket A regular (fun w => (bad w).mp) low exhaust
  let e := (V).subtypeₗᵢ
  let op := P.restrictedOperator even kl regular A.wwLevel support hn law e (subtype_full V)
  have action := P.restricted_action even kl regular A.wwLevel support hn law e (subtype_full V)
  have kill := P.restricted_kill even kl regular A.wwLevel support hn law e (subtype_full V)
  exact right_kernel_all I hn even kl mass bad Q (stdOrthonormalBasis ℂ ↥V) op
    regular action kill (evaluation V reps) (evaluation_ae V reps) (evaluation_cont V reps) a b

theorem kl_lines (z : AdeleRing (𝓞 F) F × AdeleRing (𝓞 F) F) :
    let point := traceAxis E τ L
    let vec := P.shellIn A regular (fun w => (bad w).mp) low
    let evalAt := evaluation V reps
    let B := fun i => ∏ w ∈ E, if hw : w ∈ E then (L w hw).B.A (component w hw i) else 1
    HasSum (geometricTerm (eulerTest n r₀ E (traceTests E τ L))
      (euler_scalar n even r₀ E (traceTests E τ L)) z)
      (∑ i ∈ l, (↑(B i * Primes.basis r₀ (x i)):ℂ) *
        (evalAt (point z.1) (vec i) * conj (evalAt (point z.2) (vec i)))) := by
  apply (axis_hasSum_iff E τ L S K I n even z _).mp
  exact kl_kernel_all I hn even kl mass bad regular support law low exhaust dim reps
    (translatedAxis E τ L z.1) (translatedAxis E τ L z.2)

end QuadraticTwists.Hilbert.Hecke
