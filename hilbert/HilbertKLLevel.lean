import HilbertKLFixed
import HilbertLevelAction

/-! §24. The full support bound on the original multipliers gives
one projective K₁ level, valid simultaneously for every tuple of
Hecke exponents. No global decomposition is needed at this step. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [NumberField F]
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {S : Set (Ideal (𝓞 F))} {K : ℝ} (A : WWLevelData E τ L)
    (hs : A.FullSupport) (r : Places S K → ℕ)

namespace WWLevelData
theorem kl_level :
    KLLevelSet (wwLevelIdeal E A.R) = (A.finiteLevel : Set (FinitePGL F)) := by
  ext g
  exact (A.finiteLevel_iff g).symm

include hs in
theorem kl_invariance :
    KLBiLevel (wwLevelIdeal E A.R) (finitePGLTest r E (originalTests E τ L)) := by
  unfold KLBiLevel
  rw [A.kl_level]
  exact A.finite_invariant hs r

variable [IsTotallyReal F] [Countable F]
    {ν : InfinitePlace F → Measure RealPGL} [∀ j, (ν j).IsHaarMeasure]
    {n : InfinitePlace F → ℕ} (hn : ∀ j, 3 ≤ n j) (even : ∀ j, Even (n j+1))
    (kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (ν j))
    {W : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν))}
    (law : KLOperatorLaw ν W n even)

theorem kl_fixed_mem (v : Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)) :
    v ∈ KLFixed ν W (wwLevelIdeal E A.R) ↔
    v ∈ W ∧ ∀ u ∈ A.finiteLevel, traceRight (finitePGLHaar F) ν (u,1) v = v := by
  rw [KLFixed_mem,A.kl_level]
  rfl

include hs hn law in
theorem kl_image :
    let f := finitePGLTest r E (originalTests E τ L)
    let hf := finite_pgl_regular r E (originalTests E τ L)
    let T := traceIntegral (finitePGLHaar F) ν f hf.1 hf.2 n even kl
    let V := KLFixed ν W (wwLevelIdeal E A.R)
    LinearMap.range T ≤ V ∧ Vᗮ ≤ LinearMap.ker T :=
  law (fun j => Nat.lt_succ_of_le ((show 2 ≤ 3 by decide).trans (hn j)))
    _ (wwLevelIdeal_ne E A.R) _ (A.finite_smooth hs r).1 (A.finite_smooth hs r).2.2
    (A.kl_invariance hs r) kl

end WWLevelData
end QuadraticTwists.Hilbert.Hecke
