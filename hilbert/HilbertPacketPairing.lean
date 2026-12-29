import HilbertPacketModel

/-! §24. Evaluate matrix coefficients on the entire support cylinder.
The omitted coordinates disappear by right invariance of the vector.
The diagonal coefficient then follows from the tensor pairing. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel
variable {F ι H : Type} [Field F] [NumberField F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {r : Places S K → ℕ} {x : ι → Places S K → ℝ}
    {ν : InfinitePlace F → Measure RealPGL} {n : InfinitePlace F → ℕ}
    (P : PacketModel E τ L component l r x ν n H)

def PacketModel.vector (i : l) (u : BadVectors E τ L component i.val) : H :=
  P.pure i u (fun j => (P.good i j).v) (fun j => (P.arch i j).v)

theorem PacketModel.vector_pair (i : l) (u v : BadVectors E τ L component i.val) :
    ⟪P.vector i u,P.vector i v⟫_ℂ = ∏ w, ⟪u w,v w⟫_ℂ := by
  rw [PacketModel.vector,PacketModel.vector,P.pair]
  simp [inner_self_eq_norm_sq_to_K,GoodVector.unit,fun j => (P.arch i j).data.unit]

theorem PacketModel.vector_orth (i k : l) (hne : i ≠ k) (u : BadVectors E τ L component i.val)
    (v : BadVectors E τ L component k.val) :
    ⟪P.vector i u,P.vector k v⟫_ℂ = 0 :=
  P.orth i k hne _ _ _ _ _ _

theorem PacketModel.vector_action (i : l) (v : BadVectors E τ L component i.val)
    (g : TraceGroup F) (hg : g.1 ∈ finiteCylinder (packetPlaces E S K)) :
    P.ρ g (P.vector i v) =
      P.pure i (fun w => (L w.val w.property).D.ρ (component w.val w.property i.val)
        (originalEquiv w.val (L w.val w.property) (g.1 w.val)) (v w))
        (fun j => (P.good i j).ρ (g.1 (goodPlace j)) (P.good i j).v)
        (fun j => (P.arch i j).ρ (g.2 j) (P.arch i j).v) := by
  let t := finiteTruncate (packetPlaces E S K) g.1
  have he : (t,g.2) * (t⁻¹ * g.1,1) = g := by ext <;> simp
  refine Eq.trans ?_ (P.action i v (fun j => (P.good i j).v) (fun j => (P.arch i j).v) g)
  exact (congrArg (fun a => P.ρ a (P.vector i v)) he.symm).trans
    ((P.rep _ _ _).trans (congrArg (P.ρ (t,g.2))
      (P.omitted i v _ _ _ (truncate_difference _ hg))))

def PacketModel.realCoeff (i : l) (g : InfinitePlace F → RealPGL) :=
  ∏ j, lowestCoeff (P.arch i j).ρ (P.arch i j).v (g j)

def PacketModel.finiteCoeff (i : l) (u v : BadVectors E τ L component i.val) :=
  packetMatrix E τ L (fun w => component w.val w.property i.val) u v
    (fun j => (P.good i j).coeff)

theorem PacketModel.diagonal (i : l) (u v : BadVectors E τ L component i.val)
    (g : TraceGroup F) (hg : g.1 ∈ finiteCylinder (packetPlaces E S K)) :
    ⟪P.vector i u,P.ρ g (P.vector i v)⟫_ℂ = P.finiteCoeff i u v g.1 * P.realCoeff i g.2 := by
  rw [P.vector_action i v g hg,PacketModel.vector,P.pair]
  simp only [PacketModel.finiteCoeff,packetMatrix,purePacket,GoodVector.coeff,
    Homeomorph.apply_symm_apply,PacketModel.realCoeff,lowestCoeff]

theorem PacketModel.separate (i k : l) (hne : i ≠ k) (u : BadVectors E τ L component i.val)
    (v : BadVectors E τ L component k.val) (g : TraceGroup F)
    (hg : g.1 ∈ finiteCylinder (packetPlaces E S K)) :
    ⟪P.vector i u,P.ρ g (P.vector k v)⟫_ℂ = 0 := by
  rw [P.vector_action k v g hg]
  exact P.orth i k hne _ _ _ _ _ _

end QuadraticTwists.Hilbert.Hecke
