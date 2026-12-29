import HilbertPacketPairing

/-! §24. Restricted tensor realization of the invariant space
(Knightly–Li §3.3 (8)). Spanning and the embedding are supplied.
Inner products and orthogonality follow in the ambient space. -/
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
    (P : PacketModel E τ L component l r x ν n H)

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (A : TraceLevels E τ L component l) (emb : X →ₗᵢ[ℂ] H)

abbrev TraceLevels.localFixed (i : ι) (w : E) :=
  invariantSpace (L w.val w.property).D ((A.family w).levels (A.R w)) (component w.val w.property i)

theorem TraceLevels.shell_mem (i : ι) (hi : i ∈ l) (w : E) :
    (L w.val w.property).h (component w.val w.property i) ∈ A.localFixed i w :=
  let t := L w.val w.property
  family_shell_fixed w.val t.D t.ψ t.P t.h t.H (A.label w) (A.x w)
    (A.family w) (A.R w) (A.large w) (component w.val w.property i) (A.bound i hi w)

def TraceLevels.localAction (i : ι) (hi : i ∈ l)
    (v : ∀ w, A.localFixed i w) (w : E) : A.localFixed i w :=
  let t := L w.val w.property
  fixedTest t.D t.h t.B ((A.family w).levels (A.R w))
    (component w.val w.property i) (A.shell_mem i hi w) (v w)

structure PacketSpace where
  tensor : ∀ i ∈ l, MultilinearMap ℂ (fun w => ↥(A.localFixed i w)) X
  realize : ∀ i hi u, emb (tensor i hi u) = P.vector ⟨i,hi⟩ (fun w => (u w).val)
  total : Submodule.span ℂ {z | ∃ i hi u, tensor i hi u = z} = ⊤

variable {P A emb} (Q : PacketSpace P A emb)

theorem PacketSpace.pair (i : ι) (hi : i ∈ l) (u v : ∀ w, A.localFixed i w) :
    ⟪Q.tensor i hi u,Q.tensor i hi v⟫_ℂ = ∏ w, ⟪(u w).val,(v w).val⟫_ℂ := by
  rw [← emb.inner_map_map,Q.realize,Q.realize,P.vector_pair]

theorem PacketSpace.orth (i : ι) (hi : i ∈ l) (j : ι) (hj : j ∈ l) (hne : i ≠ j)
    (u : ∀ w, A.localFixed i w) (v : ∀ w, A.localFixed j w) :
    ⟪Q.tensor i hi u,Q.tensor j hj v⟫_ℂ = 0 := by
  rw [← emb.inner_map_map,Q.realize,Q.realize]
  exact P.vector_orth _ _ (fun e => hne (congrArg Subtype.val e)) _ _

end QuadraticTwists.Hilbert.Hecke
