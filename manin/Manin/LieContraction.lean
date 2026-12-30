import Mathlib.Algebra.Lie.Nilpotent

/-! §5, Lemma 5.1. Mathlib indexes the lower central series from zero.
Thus level n here is the manuscript's level n+1. -/

namespace Manin
open LieModule

variable {K L G : Type*} [Field K] [LieRing L] [LieAlgebra K L] {n : ℕ}

theorem bracket_mem_next (x : L) {y : L} (hy : y ∈ lowerCentralSeries K L L n) :
    ⁅x,y⁆ ∈ lowerCentralSeries K L L (n + 1) := by
  rw [lowerCentralSeries_succ]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hy

theorem derived_bracket_deeper {x y : L} (hx : x ∈ lowerCentralSeries K L L 1)
    (hy : y ∈ lowerCentralSeries K L L n) :
    ⁅x,y⁆ ∈ lowerCentralSeries K L L (n + 2) := by
  rw [lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
  refine Submodule.span_induction (p := fun x _ => ⁅x,y⁆ ∈ lowerCentralSeries K L L (n + 2))
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨u,_,v,_,rfl⟩
    rw [lie_lie]
    exact (lowerCentralSeries K L L (n + 2)).sub_mem
      (bracket_mem_next u (bracket_mem_next v hy))
      (bracket_mem_next v (bracket_mem_next u hy))
  · simp
  · intro a b _ _ ha hb
    rw [add_lie]
    exact (lowerCentralSeries K L L (n + 2)).add_mem ha hb
  · intro c a _ ha
    rw [smul_lie]
    exact (lowerCentralSeries K L L (n + 2)).smul_mem c ha

variable {ℓ : L →ₗ[K] K}

/-- Choose a single rational direction, before any completion of the field. -/
theorem exists_bracket_detected
    (h : ∃ z ∈ lowerCentralSeries K L L (n + 1), ℓ z ≠ 0) :
    ∃ ξ ∈ lowerCentralSeries K L L n, ∃ x : L, ℓ ⁅x,ξ⁆ ≠ 0 := by
  obtain ⟨z,hz,hne⟩ := h
  by_contra! hzero
  apply hne
  rw [lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz
  refine Submodule.span_induction (p := fun x _ => ℓ x = 0) ?_ (map_zero ℓ) ?_ ?_ hz
  · rintro _ ⟨x,_,ξ,hξ,rfl⟩
    exact hzero ξ hξ x
  · intro a b _ _ ha hb
    rw [map_add,ha,hb,add_zero]
  · intro c a _ ha
    rw [map_smul,ha,smul_zero]

variable [Group G] {log : G → L}

theorem log_functional_additive
    (hl : ∀ g h, log (g*h) - (log g + log h) ∈ lowerCentralSeries K L L 1)
    (hz : ∀ x ∈ lowerCentralSeries K L L 1, ℓ x = 0) (g h : G) :
    ℓ (log (g*h)) = ℓ (log g) + ℓ (log h) := by
  simpa only [map_sub, map_add, sub_eq_zero] using hz _ (hl g h)

theorem exists_additive_bracket
    (hl : ∀ g h, log (g*h) - (log g + log h) ∈ lowerCentralSeries K L L 1)
    (hs : Function.Surjective log)
    (h : ∃ z ∈ lowerCentralSeries K L L (n + 1), ℓ z ≠ 0)
    (hz : ∀ z ∈ lowerCentralSeries K L L (n + 2), ℓ z = 0) :
    ∃ ξ ∈ lowerCentralSeries K L L n,
      (∃ g, ℓ ⁅log g,ξ⁆ ≠ 0) ∧
      ∀ g h, ℓ ⁅log (g*h),ξ⁆ = ℓ ⁅log g,ξ⁆ + ℓ ⁅log h,ξ⁆ := by
  obtain ⟨ξ,hξ,x,hx⟩ := exists_bracket_detected h
  obtain ⟨g,rfl⟩ := hs x
  refine ⟨ξ,hξ,⟨g,hx⟩,fun a b => ?_⟩
  have he := hz _ (derived_bracket_deeper (hl a b) hξ)
  rwa [sub_lie,add_lie,map_sub,map_add,sub_eq_zero] at he

end Manin
