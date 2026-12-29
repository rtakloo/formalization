import HilbertFiniteLevel
import HilbertPacketIntegration

/-! §24, v1 lines 5495–5518. The finite test is smooth and
bi-invariant at the common level. Multiplying by the infinite test
preserves the finite action. This verifies the finite invariance
condition used with Knightly–Li Proposition 4.1. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
open scoped Classical

theorem PGLBiInvariant.locallyConstant {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {U : Subgroup G} {f : G → ℂ}
    (h : PGLBiInvariant U f) (ho : IsOpen (U : Set G)) : IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_exists_open f).mpr fun g =>
    ⟨(fun y => g⁻¹ * y) ⁻¹' (U : Set G),ho.preimage (continuous_const.mul continuous_id),
      show g⁻¹ * g ∈ U by rw [inv_mul_cancel]; exact U.one_mem,?_⟩
  intro y hy
  simpa using h 1 U.one_mem (g⁻¹ * y) hy g

variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}

namespace WWLevelData
variable (A : WWLevelData E τ L) (hs : A.FullSupport) (r : Places S K → ℕ)

include hs in
theorem factor_invariant (w : FinitePlace F) :
    PGLBiInvariant (A.coordLevel w) (pglFactor r E (originalTests E τ L) w) := by
  unfold coordLevel pglFactor
  by_cases hw : w ∈ E
  · have ho : (originalTests E τ L).test w = originalAt w (L w hw) := dif_pos hw
    rw [dif_pos hw,if_pos hw,ho]
    exact original_invariant w (L w hw) (A.family ⟨w,hw⟩) _ (A.large _) (hs ⟨w,hw⟩)
  rw [dif_neg hw,if_neg hw]
  split <;> exact pglShell_invariant w _

include hs in
theorem finite_invariant :
    PGLBiInvariant A.finiteLevel (finitePGLTest r E (originalTests E τ L)) := by
  intro a ha b hb g
  exact finprod_congr fun w => A.factor_invariant hs r w (a w) (ha w) (b w) (hb w) (g w)

include hs in
theorem finite_smooth :
    IsLocallyConstant (finitePGLTest r E (originalTests E τ L)) ∧
    Continuous (finitePGLTest r E (originalTests E τ L)) ∧
    HasCompactSupport (finitePGLTest r E (originalTests E τ L)) := by
  letI : Fact (∀ w : FinitePlace F, IsOpen (unitAt w)) := ⟨integralPGL_open⟩
  exact ⟨(A.finite_invariant hs r).locallyConstant A.finiteLevel_open,
    finite_pgl_regular r E _⟩

variable (n : InfinitePlace F → ℕ) (even : ∀ j, Even (n j+1))

include hs in
theorem group_invariant :
    PGLBiInvariant (A.finiteLevel.prod ⊥) (wwGroupTest E τ L r n even) := by
  rintro ⟨a,x⟩ ⟨ha,hx⟩ ⟨b,y⟩ ⟨hb,hy⟩ ⟨g,z⟩
  change x = 1 at hx
  change y = 1 at hy
  subst x y
  simp only [wwGroupTest,productTest,Prod.fst_mul,Prod.snd_mul,one_mul,mul_one,
    A.finite_invariant hs r a ha b hb g]

end WWLevelData

variable {ι : Type} {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}

/-- TraceLevels.bound controls the selected components. Invariance
uses the full support of the same multiplier at every exceptional place. -/
theorem TraceLevels.original_invariance (T : TraceLevels E τ L component l)
    (hs : ∀ (v : ↥E) σ, (L v.val v.property).B.A σ ≠ 0 → (T.label v σ).1 ≤ T.R v)
    (r : Places S K → ℕ) (n : InfinitePlace F → ℕ) (even : ∀ j, Even (n j+1)) :
    PGLBiInvariant T.wwLevel.finiteLevel (finitePGLTest r E (originalTests E τ L)) ∧
    PGLBiInvariant (T.wwLevel.finiteLevel.prod ⊥) (wwGroupTest E τ L r n even) :=
  ⟨T.wwLevel.finite_invariant hs r,T.wwLevel.group_invariant hs r n even⟩

end QuadraticTwists.Hilbert.Hecke
