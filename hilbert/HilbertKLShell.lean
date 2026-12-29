import HilbertCanonicalPacket

/-! §24, equation (kernel). The shell line in the full fixed space
is represented by the exceptional unit-shell vectors and the
chosen spherical and lowest-weight vectors. The definition does
not use the integrated operator or its restriction. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {S : Set (Ideal (𝓞 F))} {K : ℝ} {r : Places S K → ℕ} {x : ι → Places S K → ℝ}
    {ν : InfinitePlace F → Measure RealPGL} [∀ j, (ν j).IsHaarMeasure]
    {n : InfinitePlace F → ℕ}
    (P : PacketModel E τ L component l r x ν n (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)))
    (A : TraceLevels E τ L component l)
    (he : P.ρ = traceRight (finitePGLHaar F) ν)
    (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    {W : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν))}
    (low : ∀ i u, P.fixedVector A i u ∈ W)

local notation "V" => KLFixed ν W (wwLevelIdeal E A.R)
namespace PacketModel

def shellIn (i : ι) : V :=
  if hi : i ∈ l then
    ⟨P.fixedVector A ⟨i,hi⟩ (fun w => ⟨_,A.shell_mem i hi w⟩),
      P.vector_mem_level A he bad low _ _⟩
  else 0

theorem shellIn_val (i : ι) (hi : i ∈ l) :
    (P.shellIn A he bad low i).val =
      P.vector ⟨i,hi⟩ (fun w => (L w.val w.property).h (component w.val w.property i)) := by
  rw [shellIn,dif_pos hi]
  rfl

end PacketModel
end QuadraticTwists.Hilbert.Hecke
