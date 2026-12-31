import Manin.UnitaryChebotarev

namespace Manin
open Filter Topology
open scoped Classical

noncomputable def unitaryPrimesBelow (P : Set ℕ) (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter fun n => n ∈ P ∧ (n : ℝ) < x

noncomputable def unitaryWindow (P : Set ℕ) (a b : ℝ) : Finset ℕ :=
  unitaryPrimesBelow P b \ unitaryPrimesBelow P a

theorem unitary_mem_below {P : Set ℕ} {n : ℕ} {x : ℝ} :
    n ∈ unitaryPrimesBelow P x ↔ 1 ≤ n ∧ n ∈ P ∧ (n : ℝ) < x := by
  rw [unitaryPrimesBelow, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Nat.le_floor h.2.2.le⟩, h.2⟩⟩

theorem unitary_mem_window {P : Set ℕ} {a b : ℝ} {n : ℕ} :
    n ∈ unitaryWindow P a b ↔ 1 ≤ n ∧ n ∈ P ∧ a ≤ (n : ℝ) ∧ (n : ℝ) < b := by
  rw [unitaryWindow, Finset.mem_sdiff, unitary_mem_below, unitary_mem_below]
  exact ⟨fun h => ⟨h.1.1, h.1.2.1, le_of_not_gt fun e => h.2 ⟨h.1.1, h.1.2.1, e⟩, h.1.2.2⟩,
    fun h => ⟨⟨h.1, h.2.1, h.2.2.2⟩, fun e => not_lt.mpr h.2.2.1 e.2.2⟩⟩

theorem unitary_below_mono (P : Set ℕ) {a b : ℝ} (h : a ≤ b) :
    unitaryPrimesBelow P a ⊆ unitaryPrimesBelow P b := by
  intro n hn
  obtain ⟨h₁,h₂,h₃⟩ := unitary_mem_below.mp hn
  exact unitary_mem_below.mpr ⟨h₁,h₂,h₃.trans_le h⟩

theorem unitary_boundary (P : Set ℕ) (x : ℝ) :
    ∃ d : Finset ℕ, d ⊆ {⌊x⌋₊} ∧ (∀ n ∈ d, (n : ℝ) = x) ∧
      Disjoint (unitaryPrimesBelow P x) d ∧
      ((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ P)) = unitaryPrimesBelow P x ∪ d := by
  let d := ((Finset.Icc 1 ⌊x⌋₊).filter fun n => n ∈ P ∧ (n : ℝ) = x)
  have he : ∀ n ∈ d, (n : ℝ) = x := fun _ h => (Finset.mem_filter.mp h).2.2
  refine ⟨d, ?_, he, Finset.disjoint_left.mpr ?_, ?_⟩
  · intro n hn
    rw [Finset.mem_singleton, ← he n hn, Nat.floor_natCast]
  · intro n h hn
    exact (unitary_mem_below.mp h).2.2.ne (he n hn)
  · ext n
    simp only [Finset.mem_filter, Finset.mem_union, d, unitaryPrimesBelow, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hn, hh⟩, hp⟩
      rcases ((Nat.le_floor_iff' (Nat.ne_of_gt hn)).mp hh).lt_or_eq with h | h
      · exact Or.inl ⟨⟨hn,hh⟩,hp,h⟩
      · exact Or.inr ⟨⟨hn,hh⟩,hp,h⟩
    · rintro (h|h) <;> exact ⟨h.1,h.2.1⟩

end Manin
