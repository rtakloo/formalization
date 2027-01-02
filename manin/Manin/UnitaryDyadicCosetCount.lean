import Manin.UnitaryDyadicSupport
import Mathlib.GroupTheory.Index

/-! Provisional A200, §29 (v1 lines 6817–6828). A finite reduction set is
partitioned by left `H` cosets. Its largest coset part therefore has at
least the total size divided by the number of cosets. The geometric
reduction and convolution estimates are separate. -/

namespace Manin

open scoped Pointwise

variable {G : Type} [Group G] [Fintype G]

/-- The finite-fiber bound for the selected largest coset part. -/
theorem unitary_dyadic_coset_count (H : Subgroup G) [H.Normal]
    (S : Finset G) (a : G)
    (hmax : ∀ b : G, (unitaryDyadicCosetPart H S b).card ≤
      (unitaryDyadicCosetPart H S a).card) :
    S.card ≤ H.index * (unitaryDyadicCosetPart H S a).card := by
  classical
  letI : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  have hcos (x b : G) :
      (QuotientGroup.mk' H x = QuotientGroup.mk' H b) ↔
        x ∈ b • (H : Set G) := by
    change ((x : G ⧸ H) = (b : G ⧸ H)) ↔ _
    rw [eq_comm, QuotientGroup.eq, mem_leftCoset_iff]
    rfl
  have hfib (b : G) :
      (S.filter fun x ↦ QuotientGroup.mk' H x = QuotientGroup.mk' H b) =
        unitaryDyadicCosetPart H S b := by
    ext x
    simp only [Finset.mem_filter, unitaryDyadicCosetPart, hcos]
  calc
    S.card = ∑ c : G ⧸ H,
        (S.filter fun x ↦ QuotientGroup.mk' H x = c).card := by
          exact Finset.card_eq_sum_card_fiberwise
            (s := S) (t := Finset.univ) (f := QuotientGroup.mk' H)
            (fun x hx ↦ Finset.mem_univ _)
    _ ≤ ∑ _c : G ⧸ H, (unitaryDyadicCosetPart H S a).card := by
      apply Finset.sum_le_sum
      intro c hc
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective c
      change (S.filter fun x ↦ QuotientGroup.mk' H x = QuotientGroup.mk' H b).card ≤
        (unitaryDyadicCosetPart H S a).card
      rw [hfib]
      exact hmax b
    _ = H.index * (unitaryDyadicCosetPart H S a).card := by
      rw [Subgroup.index_eq_card]
      simp

end Manin
