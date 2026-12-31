import Manin.BigCritical
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! §10, local integrals. Distribute the noncritical contribution to
the logarithmic height equally among the weighted critical coordinates. -/
namespace Manin

variable {J : Type*} [Fintype J] [Nonempty J] (ℓ κ : J → ℝ)

noncomputable def bigOther : Finset J :=
  Finset.univ.filter (fun k => ¬ κ k = bigA ℓ κ * ℓ k)

theorem mem_bigOther (k : J) : k ∈ bigOther ℓ κ ↔ k ∉ bigCritical ℓ κ := by
  simp only [bigOther,Finset.mem_filter,Finset.mem_univ,true_and,mem_bigCritical]

noncomputable def bigHeightProjection :
    (J → ℝ) →L[ℝ] (↥(bigCritical ℓ κ) → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u i => u i.val +
      (∑ k ∈ bigOther ℓ κ, ℓ k * u k) / ((bigB ℓ κ : ℝ) * ℓ i.val)
    map_add' := by
      intro u v
      funext i
      simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,add_div]
      ring
    map_smul' := by
      intro c u
      funext i
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      have he : (∑ k ∈ bigOther ℓ κ, ℓ k * (c * u k)) =
          c * ∑ k ∈ bigOther ℓ κ, ℓ k * u k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
      rw [he]
      ring }

theorem big_projection_apply (u : J → ℝ) (i : ↥(bigCritical ℓ κ)) :
    bigHeightProjection ℓ κ u i = u i.val +
      (∑ k ∈ bigOther ℓ κ, ℓ k * u k) / ((bigB ℓ κ : ℝ) * ℓ i.val) := rfl

theorem big_projection_axis [DecidableEq J] (i : ↥(bigCritical ℓ κ)) (t : ℝ) :
    bigHeightProjection ℓ κ (Pi.single i.val t) = Pi.single i t := by
  have hzero : (∑ k ∈ bigOther ℓ κ, ℓ k * (Pi.single i.val t : J → ℝ) k) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hne : k ≠ i.val := fun he => (mem_bigOther ℓ κ k).mp hk (he.symm ▸ i.property)
    rw [Pi.single_eq_of_ne hne,mul_zero]
  funext j
  rw [big_projection_apply,hzero,zero_div,add_zero]
  by_cases hj : j = i
  · subst j
    rw [Pi.single_eq_same,Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne (show j.val ≠ i.val from fun h => hj (Subtype.ext h)),
      Pi.single_eq_of_ne hj]

variable {ℓ}

theorem big_projection_height (hℓ : ∀ j, 0 < ℓ j) (u : J → ℝ) :
    (∑ i : ↥(bigCritical ℓ κ), ℓ i.val * bigHeightProjection ℓ κ u i) = ∑ j, ℓ j * u j := by
  have hb : (bigB ℓ κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (bigB_pos κ hℓ).ne'
  let z := ∑ k ∈ bigOther ℓ κ, ℓ k * u k
  have he (i : ↥(bigCritical ℓ κ)) : ℓ i.val * bigHeightProjection ℓ κ u i =
      ℓ i.val * u i.val + z / (bigB ℓ κ : ℝ) := by
    rw [big_projection_apply,mul_add]
    change _ + ℓ i.val * (z / ((bigB ℓ κ : ℝ) * ℓ i.val)) = _
    have hi := (hℓ i.val).ne'
    rw [div_mul_eq_div_div,mul_div_cancel₀ _ hi]
  have hs : (∑ i : ↥(bigCritical ℓ κ), ℓ i.val * u i.val) =
      ∑ j ∈ bigCritical ℓ κ, ℓ j * u j :=
    (Finset.sum_subtype (p := fun j => j ∈ bigCritical ℓ κ)
      (bigCritical ℓ κ) (fun _ => Iff.rfl) (fun j => ℓ j * u j)).symm
  simp only [he,Finset.sum_add_distrib,hs,Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,nsmul_eq_mul]
  change _ + (bigB ℓ κ : ℝ) * (z / (bigB ℓ κ : ℝ)) = _
  rw [mul_div_cancel₀ _ hb]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k => κ k = bigA ℓ κ * ℓ k) (fun k => ℓ k * u k)

theorem big_projection_mono (hℓ : ∀ j, 0 < ℓ j) : Monotone (bigHeightProjection ℓ κ) := by
  intro u v huv i
  rw [big_projection_apply,big_projection_apply]
  exact add_le_add (huv i.val) (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (huv k) (hℓ k).le)
    (mul_nonneg (Nat.cast_nonneg _) (hℓ i.val).le))

theorem big_projection_nonneg (hℓ : ∀ j, 0 < ℓ j) {u : J → ℝ} (hu : 0 ≤ u) :
    0 ≤ bigHeightProjection ℓ κ u := by
  simpa only [map_zero] using big_projection_mono κ hℓ hu

theorem big_projection_lower (hℓ : ∀ j, 0 < ℓ j) {Y : Type*} {u : Y → J → ℝ}
    (hu : ∀ j, ∃ r : ℝ, ∀ y, r ≤ u y j) :
    ∃ r : ↥(bigCritical ℓ κ) → ℝ, ∀ y, r ≤ bigHeightProjection ℓ κ (u y) := by
  choose r hr using hu
  exact ⟨bigHeightProjection ℓ κ r,fun y => big_projection_mono κ hℓ (fun j => hr j y)⟩

end Manin
