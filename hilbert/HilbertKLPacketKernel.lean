import HilbertKLPacketEigen

/-! §24, lines 5487–5540. In the kernel on the arithmetic quotient,
replace the first shell line by the tensor of the exceptional and good
integrated actions, paired with the real lowest-weight factors.
The second line is unchanged and conjugated. -/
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

local notation "V" => KLFixed ν W (wwLevelIdeal E A.R)
local notation "r₀" => heckeExponents (S:=S) (K:=K) I

def klBadShell (i : l) : BadVectors E τ L component i.val := fun w =>
  let D := L w.val w.property
  let σ := component w.val w.property i.val
  ∫ g, D.B.f g • D.D.ρ σ g (D.h σ) ∂D.D.μ

def klActedTensor (i : l) :=
  (∏ j, ∫ g, realTestPGL (n j) (even j) g *
    lowestCoeff (P.arch i j).ρ (P.arch i j).v g ∂ν j) •
  P.pure i (klBadShell (L:=L) (component:=component) i)
    (fun j => klGoodAction (P.good i j) (r₀ j)) (fun j => (P.arch i j).v)

include powers in
theorem kl_acted_tensor (i : l) :
    let vec := P.shellIn A regular (fun w => (bad w).mp) low
    let B := ∏ w ∈ E, if hw : w ∈ E then (L w hw).B.A (component w hw i.val) else 1
    klActedTensor (P:=P) I even i =
      ((B:ℂ) * (Primes.basis r₀ (x i.val):ℂ)) • (vec i.val).val := by
  intro vec B
  let u : BadVectors E τ L component i.val := fun w =>
    (L w.val w.property).h (component w.val w.property i.val)
  let b := klBadShell (L:=L) (component:=component) i
  have hb (w : E) : b w =
      ((L w.val w.property).B.A (component w.val w.property i.val) : ℂ) • u w := by
    let D := L w.val w.property
    let σ := component w.val w.property i.val
    change (∫ g, D.B.f g • D.D.ρ σ g (D.h σ) ∂D.D.μ) = (D.B.A σ : ℂ) • D.h σ
    rw [D.B.action,inner_self_eq_norm_sq_to_K,D.H.unit]
    simp
  have pair (d : BadVectors E τ L component i.val) :
      ⟪P.vector i d,P.vector i b⟫_ℂ = ⟪P.vector i d,(B:ℂ) • P.vector i u⟫_ℂ := by
    rw [inner_smul_right,P.vector_pair,P.vector_pair]
    unfold B
    rw [trace_tensor_product E τ L component,Complex.ofReal_prod]
    simp only [hb,inner_smul_right,Finset.prod_mul_distrib]
  have he : P.vector i b = (B:ℂ) • P.vector i u := by
    apply sub_eq_zero.mp
    apply inner_self_eq_zero (𝕜:=ℂ) |>.mp
    rw [inner_sub_left,inner_smul_left,inner_sub_right,inner_sub_right,pair b,pair u]
    simp
  unfold klActedTensor vec
  rw [Finset.prod_eq_one (fun j _ => (lowest_integral (P.arch i j).data).2),
    one_smul,kl_packet_eigen P powers,PacketModel.shellIn_val _ _ _ _ _ _ i.property]
  rw [he,smul_smul,mul_comm]

include hn kl mass powers support law exhaust dim in
theorem kl_acted_kernel :
    let vec := P.shellIn A regular (fun w => (bad w).mp) low
    let ev := evaluation V reps
    ∃ acted : ι → V,
      (∀ i : l, (acted i.val).val = klActedTensor (P:=P) I even i) ∧
      ∀ a b : TraceQuotient F, packetSeries (wwGroupTest E τ L r₀ n even) a b =
        ∑ i ∈ l, ev a (acted i) * conj (ev b (vec i)) := by
  intro vec ev
  let B := fun i => ∏ w ∈ E, if hw : w ∈ E then (L w hw).B.A (component w hw i) else 1
  refine ⟨fun i => ((B i:ℂ) * (Primes.basis r₀ (x i):ℂ)) • vec i,fun i =>
    (kl_acted_tensor (A:=A) (P:=P) I even bad powers regular low i).symm,?_⟩
  intro a b
  rw [kl_series (P:=P) (A:=A) I hn even kl mass bad powers regular support law low exhaust dim reps]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_smul,smul_eq_mul,mul_assoc,B,ev,vec]

end QuadraticTwists.Hilbert.Hecke
