import HilbertRealizedMask
import HilbertOldspace

/-! §23. On unit-invariant smooth vectors the unit projection is
evaluation at valuation zero times the unit indicator. It suffices
that the smooth subspace contain h₀ and the oldvectors, all of which
are unit-invariant. No evaluation on the Hilbert completion is used. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
attribute [local instance] localMeas localBorel localProper hHaar
variable (D : TestDual) (ψ : fieldAt w → ℂ) (P : KirillovAction w D ψ)
  {σ : D.Ω} {h : D.X σ} {c : ℕ} (T : NewvectorTable (D.X σ) h c)

structure UnitSamples : Prop where
  invariant : ∀ v i j, T.kir v 0 i = T.kir v 0 j
  samples : ∀ v i, ∀ᵐ y ∂P.ν, ‖y‖ = 1 → P.W σ (T.embed v) y = T.kir v 0 i
  shell : ∀ᵐ y ∂P.ν, P.W σ h y = unitIndicator w y
  scale : ∀ a : ℂ, ∀ᵐ y ∂P.ν, P.W σ (a • h) y = a * P.W σ h y

/-- Use the smooth subspace spanned by the oldvectors and h₀.
This proves radiality on that subspace only. -/
theorem radial_samples (v : T.S)
    (hv : v ∈ Submodule.span ℂ (insert T.v (Set.range T.W))) (n : ℤ) (i j : T.ι) :
    T.kir v n i = T.kir v n j := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro x (rfl|⟨k,rfl⟩)
    · rw [T.shell,T.shell]
    rw [T.values,T.values]
  · simp
  · intro x y _ _ hx hy
    simp only [map_add,Pi.add_apply,hx,hy]
  intro a x _ hx
  simp only [map_smul,Pi.smul_apply,hx]

theorem unit_samples_of_span
    (span : Submodule.span ℂ (insert T.v (Set.range T.W)) = ⊤)
    (samples : ∀ v i, ∀ᵐ y ∂P.ν, ‖y‖ = 1 → P.W σ (T.embed v) y = T.kir v 0 i)
    (shell : ∀ᵐ y ∂P.ν, P.W σ h y = unitIndicator w y)
    (scale : ∀ a : ℂ, ∀ᵐ y ∂P.ν, P.W σ (a • h) y = a * P.W σ h y) :
    UnitSamples w D ψ P T :=
  ⟨fun v => radial_samples D T v (by rw [span]; simp) 0,samples,shell,scale⟩

def unitSamplesMask (H : UnitSamples w D ψ P T) {U : FamilyOp D}
    (hu : RealizedMask w D ψ P (unitIndicator w) U) : UnitMask T (U σ) :=
  let i := Classical.choice T.u
  let L : T.S →ₗ[ℂ] ℂ :=
    { toFun := fun v => T.kir v 0 i
      map_add' := by simp
      map_smul' := by simp }
  { act := L.smulRight T.v
    lift := by
      intro v
      apply hu.vector σ
      change ∀ᵐ y ∂P.ν, unitIndicator w y * P.W σ (T.embed v) y = P.W σ (T.embed (L v • T.v)) y
      rw [map_smul,T.hv]
      filter_upwards [H.samples v i,H.shell,H.scale (L v)] with y hv hs he
      rw [he,hs]
      by_cases hy : y ∈ unitShell w
      · rw [hv hy]
        exact mul_comm _ _
      simp [unitIndicator,hy]
    mask := by
      intro v n j
      change T.kir (L v • T.v) n j = _
      rw [map_smul,Pi.smul_apply,Pi.smul_apply,T.shell]
      split
      · subst n
        rw [smul_eq_mul,mul_one]
        exact H.invariant v i j
      rw [smul_zero] }

end QuadraticTwists.Hilbert.Hecke
