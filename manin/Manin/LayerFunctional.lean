import Manin.LieContraction
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! §5. A nonzero functional on a layer is given on the corresponding
ideal and kills the next ideal. Extend it to the ambient space to perform
the bracket calculation, then restrict the answer to the original ideal. -/

namespace Manin
open LieModule

variable {K L G : Type*} [Field K] [LieRing L] [LieAlgebra K L] {n : ℕ}

/-- A choice of extension does not change any value on the layer. -/
theorem extend_layer_functional
    (l : (lowerCentralSeries K L L n).toSubmodule →ₗ[K] K)
    (hl : l ≠ 0)
    (hz : ∀ z, ∀ h : z ∈ lowerCentralSeries K L L n,
      z ∈ lowerCentralSeries K L L (n + 1) → l ⟨z,h⟩ = 0) :
    ∃ ℓ : L →ₗ[K] K, (∀ z, ∀ h : z ∈ lowerCentralSeries K L L n, ℓ z = l ⟨z,h⟩) ∧
      (∃ z ∈ lowerCentralSeries K L L n, ℓ z ≠ 0) ∧
      ∀ z ∈ lowerCentralSeries K L L (n + 1), ℓ z = 0 := by
  obtain ⟨ℓ,he⟩ := LinearMap.exists_extend l
  have he' (z) (h : z ∈ lowerCentralSeries K L L n) : ℓ z = l ⟨z,h⟩ :=
    DFunLike.congr_fun he ⟨z,h⟩
  refine ⟨ℓ,he',?_,?_⟩
  · by_contra! hzero
    exact hl (LinearMap.ext fun z => (he' z z.property).symm.trans (hzero _ z.property))
  · intro z h
    have h' := antitone_lowerCentralSeries K L L (Nat.le_succ n) h
    exact (he' z h').trans (hz z h' h)

variable [Group G] {log : G → L}

/-- The function on G uses only values of l on its domain. -/
theorem additive_map_of_layer
    (l : (lowerCentralSeries K L L (n + 1)).toSubmodule →ₗ[K] K)
    (hl : l ≠ 0)
    (hz : ∀ z, ∀ h : z ∈ lowerCentralSeries K L L (n + 1),
      z ∈ lowerCentralSeries K L L (n + 2) → l ⟨z,h⟩ = 0)
    (hlog : ∀ g h, log (g*h) - (log g + log h) ∈ lowerCentralSeries K L L 1)
    (hs : Function.Surjective log) :
    ∃ ξ, ∃ hξ : ξ ∈ lowerCentralSeries K L L n, ∃ f : G → K,
      (∀ g, f g = l ⟨⁅log g,ξ⁆,bracket_mem_next (log g) hξ⟩) ∧
      (∃ g, f g ≠ 0) ∧ ∀ g h, f (g*h) = f g + f h := by
  obtain ⟨ℓ,he,hne,hzero⟩ := extend_layer_functional l hl hz
  obtain ⟨ξ,hξ,hf,hadd⟩ := exists_additive_bracket hlog hs hne hzero
  exact ⟨ξ,hξ,fun g => ℓ ⁅log g,ξ⁆,fun g => he _ (bracket_mem_next (log g) hξ),hf,hadd⟩

end Manin

namespace Manin
open LieModule

variable {K L G : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Group G] {log : G → L}

/-- The rational map for the first layer is the original functional on log. -/
theorem additive_map_of_first_layer (l : L →ₗ[K] K) (hl : l ≠ 0)
    (hz : ∀ z ∈ lowerCentralSeries K L L 1, l z = 0)
    (hlog : ∀ g h, log (g*h) - (log g + log h) ∈ lowerCentralSeries K L L 1)
    (hs : Function.Surjective log) :
    (∃ g, l (log g) ≠ 0) ∧ ∀ g h, l (log (g*h)) = l (log g) + l (log h) := by
  refine ⟨?_,log_functional_additive hlog hz⟩
  by_contra! h
  refine hl (LinearMap.ext fun x => ?_)
  obtain ⟨g,rfl⟩ := hs x
  exact h g

end Manin
