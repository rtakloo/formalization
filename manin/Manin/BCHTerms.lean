import Manin.LayerBCH

/-! Lemma 5.1. The terms of the BCH expansion of degree at least three
lie one level below the bracket, for any bracketing of the two inputs. -/

namespace Manin
open LieModule

variable {K L : Type*} [LieRing L]

/-- A value of a Lie word in x and y with k leaves, allowing arbitrary
binary trees. The same value may be represented at several lengths. -/
inductive BCHWord (x y : L) : ℕ → L → Prop where
  | left : BCHWord x y 1 x
  | right : BCHWord x y 1 y
  | bracket {i j : ℕ} {u v : L} :
      BCHWord x y i u → BCHWord x y j v → BCHWord x y (i + j) ⁅u,v⁆

variable [Field K] [LieAlgebra K L] {n k : ℕ} {x y z : L}

theorem bchWord_leaf_or_mem (hxy : ⁅x,y⁆ ∈ lowerCentralSeries K L L (n + 1))
    (hw : BCHWord x y k z) :
    (k = 1 ∧ (z = x ∨ z = y)) ∨ z ∈ lowerCentralSeries K L L (n + 1) := by
  induction hw with
  | left => exact Or.inl ⟨rfl, Or.inl rfl⟩
  | right => exact Or.inl ⟨rfl, Or.inr rfl⟩
  | @bracket i j u v _ _ hu hv =>
    right
    rcases hv with ⟨_, hv⟩ | hv
    · rcases hu with ⟨_, hu⟩ | hu
      · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · simp
        · exact hxy
        · rw [← lie_skew]
          exact (lowerCentralSeries K L L (n + 1)).neg_mem hxy
        · simp
      · rw [← lie_skew]
        exact (lowerCentralSeries K L L (n + 1)).neg_mem
          ((lowerCentralSeries K L L (n + 1)).lie_mem hu)
    · exact (lowerCentralSeries K L L (n + 1)).lie_mem hv

/-- One branch of a word of length at least three is itself a bracket.
Bracketing with the other branch then gains one central level. -/
theorem bchWord_mem_deeper (hxy : ⁅x,y⁆ ∈ lowerCentralSeries K L L (n + 1))
    (hk : 3 ≤ k) (hw : BCHWord x y k z) :
    z ∈ lowerCentralSeries K L L (n + 2) := by
  cases hw with
  | left => exact (by decide : ¬ (3 ≤ (1 : ℕ))) hk |>.elim
  | right => exact (by decide : ¬ (3 ≤ (1 : ℕ))) hk |>.elim
  | @bracket i j u v hu hv =>
    rcases bchWord_leaf_or_mem hxy hv with ⟨rfl, _⟩ | hv'
    · rcases bchWord_leaf_or_mem hxy hu with ⟨rfl, _⟩ | hu'
      · exact (Nat.not_succ_le_self 2 hk).elim
      · rw [← lie_skew]
        exact (lowerCentralSeries K L L (n + 2)).neg_mem (bracket_mem_next v hu')
    · exact bracket_mem_next u hv'

variable {G : Type*} [Group G] {log : G → L} {a : K}

/-- The BCH input for a nilpotent Lie group. Beyond the linear and
quadratic terms only membership in the span of higher Lie words is used. -/
def BCHExpansion (log : G → L) (a : K) : Prop :=
  ∀ g h, log (g*h) - (log g + log h + a • ⁅log g,log h⁆) ∈
    Submodule.span K {z | ∃ k, 3 ≤ k ∧ BCHWord (log g) (log h) k z}

theorem layerBCH_of_expansion (n : ℕ) (he : BCHExpansion log a) :
    LayerBCH log a n := by
  intro g h hgh
  have hs : Submodule.span K {z | ∃ k, 3 ≤ k ∧ BCHWord (log g) (log h) k z} ≤
      (lowerCentralSeries K L L (n + 2) : Submodule K L) := by
    apply Submodule.span_le.mpr
    rintro z ⟨k,hk,hw⟩
    exact bchWord_mem_deeper hgh hk hw
  exact hs (he g h)

theorem log_additive_mod_derived_of_expansion (he : BCHExpansion log a) (g h : G) :
    log (g*h) - (log g + log h) ∈ lowerCentralSeries K L L 1 := by
  have hh : log h ∈ lowerCentralSeries K L L 0 := by simp
  have hgh := bracket_mem_next (log g) hh
  have hr := layerBCH_of_expansion 0 he g h hgh
  have hs := (lowerCentralSeries K L L 1).add_mem
    (antitone_lowerCentralSeries K L L (Nat.le_succ 1) hr)
    ((lowerCentralSeries K L L 1).smul_mem a hgh)
  rwa [← sub_sub, sub_add_cancel] at hs

end Manin
