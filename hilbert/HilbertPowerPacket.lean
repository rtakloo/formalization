import HilbertPacketSpan

/-! §24. Knightly–Li §4.2, Proposition 4.4 applied at every positive
power with the same spherical vector and the same two Satake
parameters. Only the index and its spherical integral proof vary.
The identification of the local representations and temperedness
are separate from this operator input. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
attribute [local instance] realPGLMeas realPGLBorel projMeas projBorel
variable {F ι : Type} [Field F] [NumberField F]

namespace GoodVector
variable {w : FinitePlace F} {x : ℝ} (D : GoodVector w x 0)

def AllPowers : Prop :=
  ∃ α β : ℂ, α*β=1 ∧ α+β=(x:ℂ) ∧ ∀ r : ℕ, 0 < r →
    (∫ g in sphericalSet w r, D.ρ (pglAtHomeo w g) D.v ∂sphericalHaar w) =
      ((↑((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^((r:ℝ)/2)):ℂ)*satakeSum α β r) • D.v

def atPower (h : D.AllPowers) (r : ℕ) : GoodVector w x r :=
  { D with
    kl := fun hr => by
      obtain ⟨α,β,hp,hs,ha⟩ := h
      exact ⟨α,β,hp,hs,ha r hr⟩ }

theorem atPower_coeff (h : D.AllPowers) (r : ℕ) :
    (D.atPower h r).coeff = D.coeff := rfl

end GoodVector

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {x : ι → Places S K → ℝ}
    {ν : InfinitePlace F → Measure RealPGL} {n : InfinitePlace F → ℕ}
    (P : PacketModel E τ L component l (fun _ => 0) x ν n H)

namespace PacketModel

def AllPowers : Prop := ∀ i j, (P.good i j).AllPowers

variable (h : P.AllPowers) (r : Places S K → ℕ)

def atPowers : PacketModel E τ L component l r x ν n H :=
  { P with good := fun i j => (P.good i j).atPower (h i j) (r j) }

theorem atPowers_action : (P.atPowers h r).ρ = P.ρ := rfl

theorem atPowers_vector (i : l) (u : BadVectors E τ L component i.val) :
    (P.atPowers h r).vector i u = P.vector i u := rfl

variable (A : TraceLevels E τ L component l)

theorem atPowers_fixedVector (i : l) (u : ∀ w, A.localFixed i.val w) :
    (P.atPowers h r).fixedVector A i u = P.fixedVector A i u := rfl

theorem atPowers_fixedSpan : (P.atPowers h r).fixedSpan A = P.fixedSpan A := rfl

end PacketModel
end QuadraticTwists.Hilbert.Hecke
