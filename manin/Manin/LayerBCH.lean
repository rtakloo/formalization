import Manin.LieContraction
import Mathlib.Tactic.Abel

/-! §5. Work modulo level n+2. When the bracket lies in level n+1,
the terms of the BCH series of degree at least three vanish there. -/

namespace Manin
open LieModule

variable {K L G : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Group G]
    {log : G → L} {a : K} {n : ℕ}

/-- Truncation for pairs whose bracket is central modulo the next level. -/
def LayerBCH (log : G → L) (a : K) (n : ℕ) : Prop :=
  ∀ g h, ⁅log g, log h⁆ ∈ lowerCentralSeries K L L (n + 1) →
    log (g*h) - (log g + log h + a • ⁅log g, log h⁆) ∈ lowerCentralSeries K L L (n + 2)

theorem layer_swap (hb : LayerBCH log a n) (ha : a + a = 1) (g h : G)
    (hh : log h ∈ lowerCentralSeries K L L n) :
    (log (g*h) - log (h*g)) - ⁅log g,log h⁆ ∈ lowerCentralSeries K L L (n + 2) := by
  have hm := bracket_mem_next (log g) hh
  have hn : ⁅log h, log g⁆ ∈ lowerCentralSeries K L L (n + 1) := by
    rw [← lie_skew]
    exact (lowerCentralSeries K L L (n + 1)).neg_mem hm
  have he := (lowerCentralSeries K L L (n + 2)).sub_mem (hb g h hm) (hb h g hn)
  have heq : a • ⁅log g, log h⁆ + a • ⁅log g, log h⁆ = ⁅log g, log h⁆ := by
    rw [← add_smul, ha, one_smul]
  rw [← lie_skew (log h) (log g), smul_neg] at he
  convert he using 1
  calc
    _ = log (g*h) - log (h*g) - (a • ⁅log g, log h⁆ + a • ⁅log g, log h⁆) := by rw [heq]
    _ = _ := by abel

theorem layer_difference (hb : LayerBCH log a n) (hi : ∀ g, log g⁻¹ = -log g)
    (u w : G) (huw : log u - log w ∈ lowerCentralSeries K L L (n + 1)) :
    log (u*w⁻¹) - (log u - log w) ∈ lowerCentralSeries K L L (n + 2) := by
  have hm := bracket_mem_next (log w) huw
  rw [lie_sub, lie_self, sub_zero] at hm
  have hk : ⁅log u,log w⁻¹⁆ ∈ lowerCentralSeries K L L (n + 2) := by
    rw [hi, lie_neg, lie_skew]
    exact hm
  have he := hb u w⁻¹ (antitone_lowerCentralSeries K L L (Nat.le_succ _) hk)
  have hsum := (lowerCentralSeries K L L (n + 2)).add_mem he
    ((lowerCentralSeries K L L (n + 2)).smul_mem a hk)
  rw [hi] at hsum
  convert hsum using 1
  abel

theorem layer_commutator (hb : LayerBCH log a n) (ha : a + a = 1)
    (hi : ∀ g, log g⁻¹ = -log g) (g h : G)
    (hh : log h ∈ lowerCentralSeries K L L n) :
    log (g*h*g⁻¹*h⁻¹) - ⁅log g,log h⁆ ∈ lowerCentralSeries K L L (n + 2) := by
  have he := layer_swap hb ha g h hh
  have hm := (lowerCentralSeries K L L (n + 1)).add_mem
    (antitone_lowerCentralSeries K L L (Nat.le_succ _) he) (bracket_mem_next (log g) hh)
  rw [sub_add_cancel] at hm
  have hd := layer_difference hb hi (g*h) (h*g) hm
  rw [mul_inv_rev, ← mul_assoc] at hd
  simpa only [sub_add_sub_cancel] using (lowerCentralSeries K L L (n + 2)).add_mem hd he

theorem layer_conjugate (hb : LayerBCH log a n) (ha : a + a = 1)
    (hi : ∀ g, log g⁻¹ = -log g) (g z : G)
    (hz : log z ∈ lowerCentralSeries K L L (n + 1)) :
    log (g*z*g⁻¹) - log z ∈ lowerCentralSeries K L L (n + 2) := by
  let u := g*z*g⁻¹*z⁻¹
  have hm := layer_commutator hb ha hi g z (antitone_lowerCentralSeries K L L (Nat.le_succ _) hz)
  have hu : log u ∈ lowerCentralSeries K L L (n + 2) := by
    simpa only [sub_add_cancel] using (lowerCentralSeries K L L (n + 2)).add_mem hm
      (bracket_mem_next (log g) hz)
  have hk := bracket_mem_next (log u) hz
  have he := hb u z (antitone_lowerCentralSeries K L L (Nat.le_succ _) hk)
  have heq : u*z = g*z*g⁻¹ := inv_mul_cancel_right _ _
  rw [heq] at he
  have hs := (lowerCentralSeries K L L (n + 2)).add_mem he
    ((lowerCentralSeries K L L (n + 2)).add_mem hu
      ((lowerCentralSeries K L L (n + 2)).smul_mem a hk))
  convert hs using 1
  abel

end Manin
