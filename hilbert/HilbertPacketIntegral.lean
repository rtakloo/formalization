import HilbertPacketFactors
import HilbertOmittedAction

/-! §24. Exact integral of the global finite test against a pure
packet. The level-zero volume assumption is the finite normalization
of v1 line 5475, applied in the original model. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] finiteGroupMeas finiteGroupBorel localPGLMeas localPGLBorel
  projMeas projBorel localMeas localBorel localProper hHaar
variable {F ι : Type} [Field F] [NumberField F] [Countable F]
    {S : Set (Ideal (𝓞 F))} {K : ℝ}
    (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    (A : TraceLevels E τ L component l)
    (mass : ∀ v : E, (L v.val v.property).D.μ ((A.family v).levels 0) = 1)
    (bad : ∀ w : FinitePlace F, w ∈ E ↔ w.maximalIdeal.asIdeal ∈ S)

include mass bad
set_option maxHeartbeats 1500000 in
theorem packet_integral (r : Places S K → ℕ)
    (b : ∀ v : E, (L v.val v.property).D.G → ℂ) (hb : ∀ v, Continuous (b v))
    (c : ∀ j : Places S K, ProjectiveAt (goodPlace j) → ℂ) (hc : ∀ j, Continuous (c j)) :
    let g := fun x => finitePGLTest r E (originalTests E τ L) x * purePacket E τ L b c x
    Integrable g (finitePGLHaar F) ∧ (∫ x, g x ∂finitePGLHaar F) =
      (∏ v : E, ∫ y, (L v.val v.property).B.f y * b v y ∂(L v.val v.property).D.μ) *
        ∏ j, ∫ y, sphericalTest (goodPlace j) (r j) y * c j y ∂sphericalHaar (goodPlace j) := by
  obtain ⟨a,ha,he,hg⟩ := packet_factors E τ L b c bad hb hc
  have hp : purePacket E τ L b c = fun x => ∏ w ∈ packetPlaces E S K, a w (x w) := by
    funext x
    rw [packet_prod E bad K (fun w => a w (x w)),purePacket]
    exact congrArg₂ (· * ·) (prod_congr rfl fun v _ => by rw [he]; rfl)
      (prod_congr rfl fun j _ => by rw [hg]; rfl)
  intro g
  unfold g
  rw [hp]
  have h := finite_split r E (originalTests E τ L) a ha
  refine ⟨h.1,h.2.trans ?_⟩
  rw [packet_prod E bad K]
  refine congrArg₂ (· * ·) (prod_congr rfl ?_) (prod_congr rfl ?_)
  · intro v _
    rw [packet_bad_test E τ L r v,he]
    exact original_integral v.val (L v.val v.property) (A.family v) (mass v) (b v) (hb v)
  intro j _
  rw [packet_good_test E τ L bad r j,hg]
  exact sphericalHaar_integral (goodPlace j) (r j) (c j) (hc j)

end QuadraticTwists.Hilbert.Hecke
