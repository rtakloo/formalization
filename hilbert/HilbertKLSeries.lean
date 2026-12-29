import HilbertPowerShell
import HilbertPacketSeries
import HilbertKLKernel

/-! §24. The quotient series at every Hecke ideal uses the fixed
zero-power packet's shell lines and continuous evaluations. -/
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
    {P : PacketModel E τ L component l (fun _ => 0) x ν n
      (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν))}
    (powers : P.AllPowers)
    (regular : P.ρ = traceRight (finitePGLHaar F) ν)
    (support : A.wwLevel.FullSupport)
    {W : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν))}
    (law : KLOperatorLaw ν W n even)
    (low : ∀ i u, P.fixedVector A i u ∈ W)
    (exhaust : KLFixed ν W (wwLevelIdeal E A.R) ≤ P.fixedSpan A)
    (dim : FiniteDimensional ℂ ↥(KLFixed ν W (wwLevelIdeal E A.R)))
    (reps : ContinuousReps (KLFixed ν W (wwLevelIdeal E A.R)))

include hn kl mass powers support law exhaust dim
local notation "V" => KLFixed ν W (wwLevelIdeal E A.R)
local notation "r₀" => heckeExponents (S:=S) (K:=K) I

theorem kl_series (a b : TraceQuotient F) :
    let vec := P.shellIn A regular (fun w => (bad w).mp) low
    let evalAt := evaluation V reps
    let B := fun i => ∏ w ∈ E, if hw : w ∈ E then (L w hw).B.A (component w hw i) else 1
    packetSeries (wwGroupTest E τ L r₀ n even) a b =
      ∑ i ∈ l, (B i : ℂ) * (Primes.basis r₀ (x i) : ℂ) *
        (evalAt a (vec i) * conj (evalAt b (vec i))) := by
  have h := kl_kernel_all (P:=P.atPowers powers r₀) (A:=A) I hn even kl mass bad regular support law low exhaust dim reps
    (leftProjection_surj (diagonalPGL F).range a).choose
    (leftProjection_surj (diagonalPGL F).range b).choose
  dsimp only at h
  rw [(leftProjection_surj (diagonalPGL F).range a).choose_spec,
    (leftProjection_surj (diagonalPGL F).range b).choose_spec] at h
  simpa only [Complex.ofReal_mul,PacketModel.atPowers_shell] using h.tsum_eq

include bad regular low reps in
theorem kl_series_hasSum (a b : TraceGroup F) :
    HasSum (fun γ : (diagonalPGL F).range => wwGroupTest E τ L r₀ n even (a⁻¹ * (γ.val * b)))
      (packetSeries (wwGroupTest E τ L r₀ n even)
        (leftProjection (diagonalPGL F).range a) (leftProjection (diagonalPGL F).range b)) := by
  rw [kl_series (P:=P) (A:=A) I hn even kl mass bad powers regular support law low exhaust dim reps]
  simpa only [Complex.ofReal_mul,PacketModel.atPowers_shell] using
    kl_kernel_all (P:=P.atPowers powers r₀) (A:=A) I hn even kl mass bad regular support law low exhaust dim reps a b

end QuadraticTwists.Hilbert.Hecke
