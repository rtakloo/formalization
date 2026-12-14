import QuadraticTwists.PlusAction

/-! # Exactly one representative per simultaneous eigenline -/
noncomputable section
namespace QuadraticTwists.Arithmetic.PlusSpace.System
open scoped Classical
variable (S : System)

theorem normal_iff (v : S.V) :
    (if S.c v = 0 then S.chosen v else S.c v = 1) ↔ S.chosen v := by
  change (if v.val 0 = 0 then S.chosen v else v.val 0 = 1) ↔ _
  split
  · rfl
  · rename_i h
    constructor
    · exact fun he => ⟨0,he,fun m hm => by omega⟩
    · rintro ⟨n,hn,hl⟩
      rcases Nat.eq_zero_or_pos n with rfl|hp
      · exact hn
      · exact (h (hl 0 hp)).elim

theorem representative (v : S.V) (hv : v ≠ 0)
    (he : ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ a : ℂ, S.T p v = a • v) :
    ∃! w : S.lines, ∃ a : ℂ, w.val = a • v := by
  have h : ∃ n : ℕ, v.val n ≠ 0 := by
    by_contra! hn
    exact hv (Subtype.ext (funext hn))
  let n := Nat.find h
  have hn : v.val n ≠ 0 := Nat.find_spec h
  have hl (m) (hm : m < n) : v.val m = 0 := not_not.mp (Nat.find_min h hm)
  let a := (v.val n)⁻¹
  have ha : a ≠ 0 := inv_ne_zero hn
  have hw : S.chosen (a • v) := by
    refine ⟨n,inv_mul_cancel₀ hn,fun m hm => ?_⟩
    change a * v.val m = 0
    rw [hl m hm,mul_zero]
  have ht : ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ b : ℂ, S.T p (a • v) = b • (a • v) := by
    intro p hp h2
    obtain ⟨b,hb⟩ := he p hp h2
    exact ⟨b,by rw [map_smul,hb,smul_comm]⟩
  refine ⟨⟨a • v,smul_ne_zero ha hv,(normal_iff S _).mpr hw,ht⟩,⟨a,rfl⟩,?_⟩
  rintro w ⟨b,hb⟩
  have hb0 : b ≠ 0 := fun hz => w.property.1 (by rw [hb,hz,zero_smul])
  have hc := (normal_iff S _).mp w.property.2.1
  rw [hb] at hc
  obtain ⟨m,hm,hm'⟩ := hc
  change b * v.val m = 1 at hm
  have heq : m = n := by
    rcases lt_trichotomy m n with hlt|heq|hgt
    · rw [hl m hlt,mul_zero] at hm
      exact (zero_ne_one hm).elim
    · exact heq
    · exact (mul_ne_zero hb0 hn (hm' n hgt)).elim
  subst m
  have hba : b = a := by simpa [a] using (eq_div_iff hn).mpr hm
  exact Subtype.ext (hb.trans (by rw [hba]))

end QuadraticTwists.Arithmetic.PlusSpace.System
