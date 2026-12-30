import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.NormedSpace.HahnBanach.SeparatingDual
import Mathlib.Analysis.NormedSpace.OperatorNorm.Bilinear

/-! §4, pp. 30–31. Split off κ as the last coordinate and choose coordinates
on its kernel. This chart is for the covering argument. It does not assert
a volume normalization or a measure-preserving property. -/

namespace Manin

/-- The map v ↦ (v − κ(v)t, κ(v)) in a choice of coordinates on ker κ. -/
theorem exists_heightChart {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {b : ℕ} (h : Module.finrank ℝ V = b)
    (κ : V →ₗ[ℝ] ℝ) {t : V} (ht : κ t = 1) :
    ∃ e : V ≃L[ℝ] ((Fin (b-1) → ℝ) × ℝ), ∀ v, (e v).2 = κ v := by
  let p : V →ₗ[ℝ] LinearMap.ker κ :=
    (LinearMap.id - κ.smulRight t).codRestrict (LinearMap.ker κ) (by
      intro v
      change κ (v - κ v • t) = 0
      simp [ht])
  let g := fun z : LinearMap.ker κ × ℝ => (z.1 : V) + z.2 • t
  have hleft : Function.LeftInverse g (p.prod κ) := by
    intro v
    change v - κ v • t + κ v • t = v
    exact sub_add_cancel _ _
  have hright : Function.RightInverse g (p.prod κ) := by
    rintro ⟨w, s⟩
    have hw : κ (w : V) = 0 := w.property
    have hs : κ ((w : V) + s • t) = s := by simp [ht, hw]
    refine Prod.ext (Subtype.ext ?_) hs
    change (w : V) + s • t - κ ((w : V) + s • t) • t = w
    rw [hs, add_sub_cancel_right]
  let split := LinearEquiv.ofBijective (p.prod κ) ⟨hleft.injective, hright.surjective⟩
  have dim : Module.finrank ℝ (LinearMap.ker κ) = Module.finrank ℝ (Fin (b-1) → ℝ) := by
    have hsplit := split.finrank_eq
    rw [Module.finrank_prod, Module.finrank_self, h] at hsplit
    rw [Module.finrank_pi, Fintype.card_fin, hsplit, Nat.add_sub_cancel]
  let e := LinearEquiv.ofFinrankEq _ _ dim
  exact ⟨(split.trans (e.prodCongr (LinearEquiv.refl ℝ ℝ))).toContinuousLinearEquiv, fun _ => rfl⟩

/-- Apply the splitting to evaluation at a nonzero anticanonical class. -/
theorem exists_dualChart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {b : ℕ} (h : Module.finrank ℝ E = b) {a : E} (ha : a ≠ 0) :
    ∃ e : (E →L[ℝ] ℝ) ≃L[ℝ] ((Fin (b-1) → ℝ) × ℝ), ∀ v, (e v).2 = v a := by
  obtain ⟨t, ht⟩ := SeparatingDual.exists_eq_one (R := ℝ) ha
  have hd : Module.finrank ℝ (E →L[ℝ] ℝ) = b := by
    let f : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
    exact f.finrank_eq.symm.trans (Subspace.dual_finrank_eq.trans h)
  exact exists_heightChart hd (ContinuousLinearMap.apply ℝ ℝ a).toLinearMap (t := t) ht

end Manin
