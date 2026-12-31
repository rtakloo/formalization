import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith

/-! §10, equation (critical). Work in the boundary coordinates in
which the effective cone is the nonnegative orthant. -/
namespace Manin

variable {J : Type*} [Fintype J] [Nonempty J] (ℓ κ : J → ℝ)

noncomputable def bigA : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => κ j / ℓ j)

noncomputable def bigCritical : Finset J :=
  Finset.univ.filter (fun j => κ j = bigA ℓ κ * ℓ j)

noncomputable def bigB : ℕ := (bigCritical ℓ κ).card

noncomputable def bigSlack (j : J) : ℝ := bigA ℓ κ * ℓ j - κ j

theorem mem_bigCritical (j : J) :
    j ∈ bigCritical ℓ κ ↔ κ j = bigA ℓ κ * ℓ j := by
  simp only [bigCritical,Finset.mem_filter,Finset.mem_univ,true_and]

theorem bigSlack_zero_iff (j : J) :
    bigSlack ℓ κ j = 0 ↔ j ∈ bigCritical ℓ κ := by
  rw [bigSlack,sub_eq_zero,mem_bigCritical,eq_comm]

theorem big_ratio_le (j : J) : κ j / ℓ j ≤ bigA ℓ κ :=
  Finset.le_sup' (fun i => κ i / ℓ i) (Finset.mem_univ j)

variable {ℓ κ}

theorem bigA_pos (hℓ : ∀ j, 0 < ℓ j) (hκ : ∀ j, 0 < κ j) : 0 < bigA ℓ κ := by
  obtain ⟨j⟩ := ‹Nonempty J›
  exact (div_pos (hκ j) (hℓ j)).trans_le (big_ratio_le ℓ κ j)

theorem bigCritical_nonempty (κ : J → ℝ) (hℓ : ∀ j, 0 < ℓ j) :
    (bigCritical ℓ κ).Nonempty := by
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => κ i / ℓ i)
  exact ⟨j,(mem_bigCritical ℓ κ j).mpr ((div_eq_iff (hℓ j).ne').mp hj.symm)⟩

theorem bigB_pos (κ : J → ℝ) (hℓ : ∀ j, 0 < ℓ j) : 0 < bigB ℓ κ :=
  Finset.card_pos.mpr (bigCritical_nonempty κ hℓ)

theorem big_effective_iff (κ : J → ℝ) (hℓ : ∀ j, 0 < ℓ j) (t : ℝ) :
    (∀ j, 0 ≤ t * ℓ j - κ j) ↔ bigA ℓ κ ≤ t := by
  simp only [bigA,Finset.sup'_le_iff,Finset.mem_univ,forall_true_left,sub_nonneg]
  exact forall_congr' fun j => (div_le_iff₀ (hℓ j)).symm

theorem big_threshold (κ : J → ℝ) (hℓ : ∀ j, 0 < ℓ j) :
    IsLeast {t : ℝ | ∀ j, 0 ≤ t * ℓ j - κ j} (bigA ℓ κ) :=
  ⟨(big_effective_iff κ hℓ _).mpr le_rfl,fun t ht => (big_effective_iff κ hℓ t).mp ht⟩

theorem bigSlack_nonneg (κ : J → ℝ) (hℓ : ∀ j, 0 < ℓ j) (j : J) :
    0 ≤ bigSlack ℓ κ j := (big_threshold κ hℓ).1 j

theorem bigSlack_pos (hℓ : ∀ j, 0 < ℓ j) {j : J} (hj : j ∉ bigCritical ℓ κ) :
    0 < bigSlack ℓ κ j :=
  lt_of_le_of_ne (bigSlack_nonneg κ hℓ j) (Ne.symm (mt (bigSlack_zero_iff ℓ κ j).mp hj))

theorem big_ratio_lt (hℓ : ∀ j, 0 < ℓ j) {j : J} (hj : j ∉ bigCritical ℓ κ) :
    κ j / ℓ j < bigA ℓ κ :=
  (div_lt_iff₀ (hℓ j)).mpr (sub_pos.mp (bigSlack_pos hℓ hj))

/-- The same positive gap works for the coefficient and for the ratio.
When all components are critical the estimate is vacuous. -/
theorem big_uniform_gap (κ : J → ℝ) (hℓ : ∀ j, 0 < ℓ j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j ∉ bigCritical ℓ κ,
      δ ≤ bigSlack ℓ κ j ∧ κ j / ℓ j ≤ bigA ℓ κ - δ := by
  classical
  let d := fun j => if j ∈ bigCritical ℓ κ then (1 : ℝ) else
    min (bigSlack ℓ κ j) (bigA ℓ κ - κ j / ℓ j)
  refine ⟨Finset.univ.inf' Finset.univ_nonempty d,?_,fun j hj => ?_⟩
  · apply (Finset.lt_inf'_iff _).mpr
    intro j _
    by_cases h : j ∈ bigCritical ℓ κ
    · simp only [d,if_pos h]
      exact zero_lt_one
    · dsimp only [d]
      rw [if_neg h]
      exact lt_min (bigSlack_pos hℓ h) (sub_pos.mpr (big_ratio_lt hℓ h))
  · have he := Finset.inf'_le d (Finset.mem_univ j)
    dsimp only [d] at he
    rw [if_neg hj,le_min_iff] at he
    exact ⟨he.1,by linarith only [he.2]⟩

/-- A finite set of pole allowances is bounded by a common integral
multiple of the adjoint coefficients exactly when no pole is required
on any critical component. -/
theorem big_allowance_iff (κ : J → ℝ) (hℓ : ∀ j, 0 < ℓ j) (u : J → ℝ) :
    (∀ j ∈ bigCritical ℓ κ, u j ≤ 0) ↔
      ∃ m : ℕ, ∀ j, u j ≤ (m : ℝ) * bigSlack ℓ κ j := by
  constructor
  · intro hu
    obtain ⟨m,hm⟩ := exists_nat_gt
      (Finset.univ.sup' Finset.univ_nonempty (fun j => u j / bigSlack ℓ κ j))
    refine ⟨m,fun j => ?_⟩
    by_cases hj : j ∈ bigCritical ℓ κ
    · rw [(bigSlack_zero_iff ℓ κ j).mpr hj,mul_zero]
      exact hu j hj
    · exact (div_le_iff₀ (bigSlack_pos hℓ hj)).mp
        ((Finset.le_sup' (fun k => u k / bigSlack ℓ κ k) (Finset.mem_univ j)).trans hm.le)
  · rintro ⟨m,hm⟩ j hj
    simpa only [(bigSlack_zero_iff ℓ κ j).mpr hj,mul_zero] using hm j

end Manin
