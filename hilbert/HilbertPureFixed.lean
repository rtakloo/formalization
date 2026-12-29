import HilbertPacketSpace
import HilbertKLLevel

/-! §24. The actual restricted tensor is fixed at the common finite
level. Exceptional places use the original level, all good places
use the integral subgroup, and omitted coordinates act trivially. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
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

theorem RealVector.one_action {μ : Measure RealPGL} {k : ℕ} (D : RealVector μ k) :
    D.ρ 1 D.v = D.v := by
  apply (D.ρ 1).injective
  rw [← D.data.rep,one_mul]

theorem TraceLevels.integral_away {g : FinitePGL F} (hg : g ∈ A.wwLevel.finiteLevel)
    (w : FinitePlace F) (hw : w ∉ E) : g w ∈ integralPGL (fieldAt w) := by
  have h := hg w
  rwa [WWLevelData.coordLevel,dif_neg hw] at h

theorem TraceLevels.integral_at {g : FinitePGL F} (hg : g ∈ A.wwLevel.finiteLevel)
    (w : ↥E) : originalEquiv w.val (L w.val w.property) (g w.val) ∈
      (A.family w).levels (A.R w) := by
  have h := hg w.val
  rw [WWLevelData.coordLevel,dif_pos w.property] at h
  exact h

namespace PacketModel
def fixedVector (i : l) (u : ∀ w, A.localFixed i.val w) : H :=
  P.vector i (fun w => (u w).val)

theorem fixedVector_pair (i : l) (u v : ∀ w, A.localFixed i.val w) :
    ⟪P.fixedVector A i u,P.fixedVector A i v⟫_ℂ = ∏ w, ⟪u w,v w⟫_ℂ :=
  P.vector_pair i _ _

theorem vector_fixed (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    (i : l) (u : ∀ w, A.localFixed i.val w)
    (g : FinitePGL F) (hg : g ∈ A.wwLevel.finiteLevel) :
    P.ρ (g,1) (P.fixedVector A i u) = P.fixedVector A i u := by
  have hc : g ∈ finiteCylinder (packetPlaces E S K) :=
    fun w hw => A.integral_away hg w (fun h => hw (mem_union_left _ h))
  rw [fixedVector,P.vector_action _ _ (g,1) hc,vector]
  congr 1
  · funext w
    exact (u w).property _ (A.integral_at hg w)
  · funext j
    apply (P.good i j).fixed
    exact A.integral_away hg _ fun h =>
      disjoint_left.mp (good_disjoint E bad K) h (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
  funext j
  exact (P.arch i j).one_action

end PacketModel
end QuadraticTwists.Hilbert.Hecke
