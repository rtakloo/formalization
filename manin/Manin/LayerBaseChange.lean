import Manin.LieContraction

/-! Lemma 5.1. Extension of a rational central functional to a local field.
The detecting direction is fixed before the field extension. -/

namespace Manin
open LieModule TensorProduct

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (E : Type*) [Field E] [Algebra K E] {n : ℕ}

/-- Scalar extension of the linear functional, identifying E ⊗ K with E. -/
noncomputable def layerBaseChange (ℓ : L →ₗ[K] K) : (E ⊗[K] L) →ₗ[E] E :=
  (TensorProduct.AlgebraTensorModule.rid K E E).toLinearMap.comp (ℓ.baseChange E)

theorem layerBaseChange_tmul (ℓ : L →ₗ[K] K) (a : E) (x : L) :
    layerBaseChange E ℓ (a ⊗ₜ[K] x) = a * algebraMap K E (ℓ x) := by
  simp only [layerBaseChange, LinearMap.comp_apply, LinearMap.baseChange_tmul,
    LinearEquiv.coe_coe, TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_comm a]

theorem lowerCentralSeries_tmul (a : E) {x : L} (hx : x ∈ lowerCentralSeries K L L n) :
    a ⊗ₜ[K] x ∈ lowerCentralSeries E (E ⊗[K] L) (E ⊗[K] L) n := by
  rw [LieSubmodule.lowerCentralSeries_tensor_eq_baseChange K E L L]
  exact LieSubmodule.tmul_mem_baseChange_of_mem a hx

variable {ℓ : L →ₗ[K] K}

/-- Annihilation of any level of the lower central series survives extension. -/
theorem layerBaseChange_zero (hz : ∀ x ∈ lowerCentralSeries K L L n, ℓ x = 0) :
    ∀ y ∈ lowerCentralSeries E (E ⊗[K] L) (E ⊗[K] L) n, layerBaseChange E ℓ y = 0 := by
  intro y hy
  rw [LieSubmodule.lowerCentralSeries_tensor_eq_baseChange K E L L,
    LieSubmodule.mem_baseChange_iff] at hy
  have hsub : Submodule.span E
      (((lowerCentralSeries K L L n) : Submodule K L).map (TensorProduct.mk K E L 1) :
        Set (E ⊗[K] L)) ≤ LinearMap.ker (layerBaseChange E ℓ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change layerBaseChange E ℓ ((1 : E) ⊗ₜ[K] x) = 0
    rw [layerBaseChange_tmul, hz x hx, map_zero, mul_zero]
  exact hsub hy

theorem layerBaseChange_detects {x : L} (hx : ℓ x ≠ 0) :
    layerBaseChange E ℓ ((1 : E) ⊗ₜ[K] x) ≠ 0 := by
  rw [layerBaseChange_tmul, one_mul]
  exact (map_ne_zero (algebraMap K E)).mpr hx

theorem layerBaseChange_detects_level
    (h : ∃ x ∈ lowerCentralSeries K L L n, ℓ x ≠ 0) :
    ∃ y ∈ lowerCentralSeries E (E ⊗[K] L) (E ⊗[K] L) n, layerBaseChange E ℓ y ≠ 0 := by
  obtain ⟨x, hx, hne⟩ := h
  exact ⟨(1 : E) ⊗ₜ[K] x, lowerCentralSeries_tmul E 1 hx, layerBaseChange_detects E hne⟩

theorem layerBaseChange_bracket (ℓ : L →ₗ[K] K) (x ξ : L) :
    layerBaseChange E ℓ ⁅(1 : E) ⊗ₜ[K] x, (1 : E) ⊗ₜ[K] ξ⁆ =
      algebraMap K E (ℓ ⁅x,ξ⁆) := by
  rw [LieAlgebra.ExtendScalars.bracket_tmul, layerBaseChange_tmul, one_mul, one_mul]

theorem layerBaseChange_detected_pair {ξ x : L} (hξ : ξ ∈ lowerCentralSeries K L L n)
    (hx : ℓ ⁅x,ξ⁆ ≠ 0) :
    (1 : E) ⊗ₜ[K] ξ ∈ lowerCentralSeries E (E ⊗[K] L) (E ⊗[K] L) n ∧
    layerBaseChange E ℓ ⁅(1 : E) ⊗ₜ[K] x, (1 : E) ⊗ₜ[K] ξ⁆ ≠ 0 := by
  refine ⟨lowerCentralSeries_tmul E 1 hξ, ?_⟩
  rw [layerBaseChange_bracket]
  exact (map_ne_zero (algebraMap K E)).mpr hx

/-- For the direction chosen over K, surjectivity and the first-order
logarithm identity over E yield the required nonzero additive function. -/
theorem layerBaseChange_additive_bracket {G : Type*} [Group G] {log : G → E ⊗[K] L}
    {ξ x : L} (hξ : ξ ∈ lowerCentralSeries K L L n) (hx : ℓ ⁅x,ξ⁆ ≠ 0)
    (hz : ∀ z ∈ lowerCentralSeries K L L (n + 2), ℓ z = 0)
    (hl : ∀ g h, log (g*h) - (log g + log h) ∈
      lowerCentralSeries E (E ⊗[K] L) (E ⊗[K] L) 1)
    (hs : Function.Surjective log) :
    let f := fun g => layerBaseChange E ℓ ⁅log g, (1 : E) ⊗ₜ[K] ξ⁆
    (∃ g, f g ≠ 0) ∧ ∀ g h, f (g*h) = f g + f h := by
  obtain ⟨hξ', hx'⟩ := layerBaseChange_detected_pair E hξ hx
  obtain ⟨g,hg⟩ := hs ((1 : E) ⊗ₜ[K] x)
  refine ⟨⟨g, by simpa only [hg] using hx'⟩, fun a b => ?_⟩
  have he := layerBaseChange_zero E hz _ (derived_bracket_deeper (hl a b) hξ')
  rwa [sub_lie, add_lie, map_sub, map_add, sub_eq_zero] at he

end Manin
