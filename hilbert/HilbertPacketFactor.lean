import HilbertAmbientOperator
import HilbertPacketSpace

/-! §24. Identify the restricted operator by testing against the
spanning fixed tensors, including the orthogonal components. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar projMeas projBorel
variable {F ι H : Type} [Field F] [NumberField F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {r : Places S K → ℕ} {x : ι → Places S K → ℝ}
    {ν : InfinitePlace F → Measure RealPGL} {n : InfinitePlace F → ℕ}
    {P : PacketModel E τ L component l r x ν n H}

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

variable [Countable F] [∀ j, (ν j).IsHaarMeasure] [CompleteSpace H]
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {A : TraceLevels E τ L component l} {emb : X →ₗᵢ[ℂ] H} (Q : PacketSpace P A emb)
    (even : ∀ j, Even (n j+1))
    (kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (ν j))
    (mass : ∀ w : E, (L w.val w.property).D.μ ((A.family w).levels 0) = 1)
    (bad : ∀ w : FinitePlace F, w ∈ E ↔ w.maximalIdeal.asIdeal ∈ S)
    (op : X →ₗ[ℂ] X)
    (action : ∀ y, P.operator even kl (emb y) = emb (op y))

include action
theorem PacketSpace.cross (i : ι) (hi : i ∈ l) (j : ι) (hj : j ∈ l) (hne : i ≠ j)
    (u : ∀ w, A.localFixed i w) (v : ∀ w, A.localFixed j w) :
    ⟪Q.tensor i hi u,op (Q.tensor j hj v)⟫_ℂ = 0 := by
  rw [← emb.inner_map_map,← action,Q.realize,Q.realize,P.weak]
  exact packet_separate P even _ _ (fun e => hne (congrArg Subtype.val e)) _ _

include mass bad
theorem PacketSpace.diagonal (i : ι) (hi : i ∈ l) (u v : ∀ w, A.localFixed i w) :
    ⟪Q.tensor i hi u,op (Q.tensor i hi v)⟫_ℂ =
      ⟪Q.tensor i hi u,(Primes.basis r (x i):ℂ) • Q.tensor i hi (A.localAction i hi v)⟫_ℂ := by
  rw [← emb.inner_map_map,← action,Q.realize,Q.realize,P.weak]
  refine (packet_diagonal P even A mass bad ⟨i,hi⟩ (fun w => (u w).val)
    (fun w => (v w).val)).2.trans ?_
  rw [inner_smul_right,Q.pair,mul_comm]
  refine congrArg (fun z : ℂ => (Primes.basis r (x i):ℂ) * z) (Finset.prod_congr rfl ?_)
  intro w _
  let t := L w.val w.property
  let σ := component w.val w.property i
  exact (packet_rank_one t.D t.h t.B σ (u w).val (v w).val).symm.trans
    (fixed_integral t.D t.h t.B _ σ (A.shell_mem i hi w) (u w) (v w)).2

theorem PacketSpace.factor (i : ι) (hi : i ∈ l) (v : ∀ w, A.localFixed i w) :
    op (Q.tensor i hi v) = (Primes.basis r (x i):ℂ) • Q.tensor i hi (A.localAction i hi v) := by
  apply ext_inner_left ℂ
  intro y
  have hy : y ∈ Submodule.span ℂ {z | ∃ j hj u, Q.tensor j hj u = z} := by rw [Q.total]; simp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨j,hj,u,rfl⟩
    by_cases he : j = i
    · subst j
      exact Q.diagonal even kl mass bad op action i hi u v
    rw [Q.cross even kl op action j hj i hi he,inner_smul_right,Q.orth j hj i hi he,mul_zero]
  · simp
  · intro a b _ _ ha hb
    rw [inner_add_left,inner_add_left,ha,hb]
  intro a z _ hz
  rw [inner_smul_left,inner_smul_left,hz]

def PacketSpace.toTraceTensor
    (mass : ∀ w : E, (L w.val w.property).D.μ ((A.family w).levels 0) = 1)
    (bad : ∀ w : FinitePlace F, w ∈ E ↔ w.maximalIdeal.asIdeal ∈ S)
    (action : ∀ y, P.operator even kl (emb y) = emb (op y)) :
    TraceTensor E τ L component l (fun i => Primes.basis r (x i)) op where
  level := fun w => (A.family w).levels (A.R w)
  fixed := A.shell_mem
  tensor := Q.tensor
  pair := Q.pair
  orth := Q.orth
  total := Q.total
  factor := Q.factor even kl mass bad op action

end QuadraticTwists.Hilbert.Hecke
