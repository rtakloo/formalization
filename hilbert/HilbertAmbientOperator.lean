import HilbertIsometricIntegral
import HilbertPacketIntegration

/-! §24. Define the ambient operator by the vector-valued Bochner
integral, on the group with normalized finite measure. The scalar
pairing formula follows from this construction. -/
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

set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 85000
variable [Countable F] [∀ j, (ν j).IsHaarMeasure]
    (even : ∀ j, Even (n j+1))
    (kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (ν j))
local notation "dg" => Measure.prod (finitePGLHaar F) (Measure.pi ν)

theorem product_test_integrable {G V : Type} [Fintype V] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {μ : Measure G}
    [IsFiniteMeasureOnCompacts μ] {ν : V → Measure RealPGL} [∀ j, (ν j).IsHaarMeasure]
    {f : G → ℂ} (hf : Continuous f) (hs : HasCompactSupport f)
    (n : V → ℕ) (ev : ∀ j, Even (n j+1))
    (h : ∀ j, Integrable (realTestPGL (n j) (ev j)) (ν j)) :
    Integrable (productTest f n ev) (μ.prod (Measure.pi ν)) := by
  have hu := hf.integrable_of_hasCompactSupport (μ:=μ) hs
  have hv : ∀ j, SigmaFinite (ν j) := fun _ => inferInstance
  have hr := @Integrable.fintype_prod_dep ℂ _ V _ (fun _ => RealPGL)
    (fun j => realTestPGL (n j) (ev j)) (fun j => ⟨ν j⟩) hv h
  exact hu.mul_prod hr

include kl in
theorem group_test_integrable (r : Places S K → ℕ) (L : ∀ w ∈ E, TracePlace w (τ w)
    (localExponent (differentIdeal ℤ (𝓞 F)) w)) :
    Integrable (wwGroupTest E τ L r n even) dg := by
  have hf := finite_pgl_regular r E (originalTests E τ L)
  exact product_test_integrable (μ:=finitePGLHaar F) (ν:=ν) hf.1 hf.2 n even kl

variable [CompleteSpace H]

def PacketModel.operator : H →ₗ[ℂ] H :=
  isometricIntegral (G:=TraceGroup F) (μ:=dg) (f:=wwGroupTest E τ L r n even) P.ρ P.cont
    (product_test_cont (finite_pgl_regular r E (originalTests E τ L)).1 n even)
    (group_test_integrable even kl r L)

theorem PacketModel.weak (u v : H) :
    ⟪u,P.operator even kl v⟫_ℂ =
      ∫ g, wwGroupTest E τ L r n even g * ⟪u,P.ρ g v⟫_ℂ ∂dg :=
  isometricIntegral_pair P.ρ P.cont
    (product_test_cont (finite_pgl_regular r E (originalTests E τ L)).1 n even)
    (group_test_integrable even kl r L) u v

end QuadraticTwists.Hilbert.Hecke
