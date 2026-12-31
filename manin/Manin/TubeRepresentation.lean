import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.L2Space

/-! §6. Pullback by a measure-preserving right action gives a unitary
representation on the squared-integrable functions. -/

namespace Manin

open MeasureTheory Filter

variable {G X : Type*} [Group G] [MeasurableSpace X]

/-- Composition reverses the order of the two maps in a right action,
so the pullbacks have the usual representation law. -/
theorem exists_tube_representation_ae (π : Measure X) {T : G → X → X}
    (hπ : ∀ t, MeasurePreserving (T t) π π) (h1 : ∀ x, T 1 x = x)
    (hmul : ∀ g h x, T h (T g x) = T (g*h) x) :
    ∃ B : G →* (Lp ℂ 2 π ≃ₗᵢ[ℂ] Lp ℂ 2 π), ∀ g v, B g v =ᵐ[π] v ∘ T g := by
  let A : G → (Lp ℂ 2 π →ₗᵢ[ℂ] Lp ℂ 2 π) :=
    fun g => Lp.compMeasurePreservingₗᵢ ℂ (T g) (hπ g)
  have ha (g : G) (v : Lp ℂ 2 π) : A g v =ᵐ[π] v ∘ T g :=
    Lp.coeFn_compMeasurePreserving v (hπ g)
  have hA1 (v : Lp ℂ 2 π) : A 1 v = v := by
    apply Lp.ext
    exact (ha 1 v).trans (Eventually.of_forall fun x => congrArg v (h1 x))
  have hAmul (g h : G) (v : Lp ℂ 2 π) : A (g*h) v = A g (A h v) := by
    apply Lp.ext
    refine (ha (g*h) v).trans (EventuallyEq.symm ((ha g (A h v)).trans ?_))
    exact ((hπ g).quasiMeasurePreserving.ae_eq (ha h v)).trans
      (Eventually.of_forall fun x => congrArg v (hmul g h x))
  have hsur (g : G) : Function.Surjective (A g) := by
    intro v
    exact ⟨A g⁻¹ v, by rw [← hAmul, mul_inv_cancel, hA1]⟩
  let B : G →* (Lp ℂ 2 π ≃ₗᵢ[ℂ] Lp ℂ 2 π) :=
    { toFun := fun g => LinearIsometryEquiv.ofSurjective (A g) (hsur g)
      map_one' := LinearIsometryEquiv.ext hA1
      map_mul' := fun g h => LinearIsometryEquiv.ext (hAmul g h) }
  exact ⟨B, ha⟩

theorem exists_tube_representation [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
    (π : Measure X) [IsFiniteMeasure π] {T : G → C(X,X)}
    (hπ : ∀ t, MeasurePreserving (T t) π π) (h1 : ∀ x, T 1 x = x)
    (hmul : ∀ g h x, T h (T g x) = T (g*h) x) :
    ∃ B : G →* (Lp ℂ 2 π ≃ₗᵢ[ℂ] Lp ℂ 2 π), ∀ t f,
      B t (ContinuousMap.toLp 2 π ℂ f) = ContinuousMap.toLp 2 π ℂ (f.comp (T t)) := by
  obtain ⟨B,hB⟩ := exists_tube_representation_ae π (T := fun g => T g) hπ h1 hmul
  refine ⟨B, fun t f => Lp.ext ?_⟩
  refine (hB t _).trans ?_
  exact ((hπ t).quasiMeasurePreserving.ae_eq
    (ContinuousMap.coeFn_toLp (p := 2) π f (𝕜 := ℂ))).trans
    (ContinuousMap.coeFn_toLp (p := 2) π (f.comp (T t)) (𝕜 := ℂ)).symm

end Manin
