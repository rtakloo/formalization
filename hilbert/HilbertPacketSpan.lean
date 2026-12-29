import HilbertPairMultilinear
import HilbertPureFixed

/-! §24. A spanning system of pure tensors determines a PacketSpace
on the target submodule with its canonical inclusion. -/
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
    (A : TraceLevels E τ L component l)

theorem subtype_full (V : Submodule ℂ H) :
    LinearMap.range V.subtypeₗᵢ.toLinearMap = V := by
  rw [Submodule.subtypeₗᵢ_toLinearMap,Submodule.range_subtype]

namespace PacketModel

def fixedSpan : Submodule ℂ H :=
  Submodule.span ℂ {z | ∃ i : l, ∃ u, P.fixedVector A i u = z}

variable (V : Submodule ℂ H) (hin : ∀ i u, P.fixedVector A i u ∈ V)
    (ht : V ≤ P.fixedSpan A)

include hin ht in
theorem fixedSpan_eq : P.fixedSpan A = V := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ht
  rintro _ ⟨i,u,rfl⟩
  exact hin i u

def tensorIn (i : l) : MultilinearMap ℂ (fun w => ↥(A.localFixed i.val w)) V :=
  pairMultilinear (fun u => ⟨P.fixedVector A i u,hin i u⟩)
    (fun u v => P.fixedVector_pair A i u v)

def spaceOfSpan : PacketSpace P A V.subtypeₗᵢ where
  tensor := fun i hi => P.tensorIn A V hin ⟨i,hi⟩
  realize := fun _ _ _ => rfl
  total := by
    have he : V.subtype '' {z | ∃ i hi u, P.tensorIn A V hin ⟨i,hi⟩ u = z} =
        {z | ∃ i : l, ∃ u, P.fixedVector A i u = z} := by
      ext z
      constructor
      · rintro ⟨_,⟨i,hi,u,rfl⟩,rfl⟩
        exact ⟨⟨i,hi⟩,u,rfl⟩
      rintro ⟨⟨i,hi⟩,u,rfl⟩
      exact ⟨_,⟨i,hi,u,rfl⟩,rfl⟩
    apply Submodule.map_injective_of_injective V.injective_subtype
    rw [Submodule.map_subtype_top,Submodule.map_span,he]
    exact P.fixedSpan_eq A V hin ht

end PacketModel
end QuadraticTwists.Hilbert.Hecke
