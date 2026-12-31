import Manin.BigRestrictedDensity
import Manin.BigProjection

/-! The sum in boundary coordinates determines the projected height
and the factorization of its inverse power. On each point all but
finitely many good coordinates vanish. -/
namespace Manin
open MeasureTheory Filter Set

variable {X : ℕ → Type*} {R : ∀ i, Set (X i)}
    {A : Type*} [Fintype A] {Z : A → Type*} {J : Type*} [Fintype J] [Nonempty J]
    (ℓ κ : J → ℝ) {u : ∀ i, X i → J → ℝ} (v : ∀ j, Z j → J → ℝ)
    (h0 : ∀ i, ∀ x ∈ R i, u i x = 0)

noncomputable def bigLocalPower (x : J → ℝ) : ℝ :=
  (Real.exp (∑ j, ℓ j * x j)) ^ (-bigA ℓ κ)

theorem big_local_power_exp (x : J → ℝ) :
    bigLocalPower ℓ κ x = Real.exp (-bigA ℓ κ * ∑ j, ℓ j * x j) := by
  rw [bigLocalPower,← Real.exp_mul,mul_comm]

theorem big_local_power_sum {I : Type*} [Fintype I] (f : I → J → ℝ) :
    bigLocalPower ℓ κ (∑ i, f i) = ∏ i, bigLocalPower ℓ κ (f i) := by
  simp only [big_local_power_exp,Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm,Real.exp_sum]

theorem big_local_power_add (x y : J → ℝ) :
    bigLocalPower ℓ κ (x + y) = bigLocalPower ℓ κ x * bigLocalPower ℓ κ y := by
  simp only [big_local_power_exp,Pi.add_apply,mul_add,Finset.sum_add_distrib,Real.exp_add]

include h0

theorem big_power_product (x : ↥(restrictedSpace R) × (∀ j, Z j)) :
    bigLocalPower ℓ κ ((∑' i, u i (x.1.val i)) + ∑ j, v j (x.2 j)) =
      (∏' i, bigLocalPower ℓ κ (u i (x.1.val i))) * ∏ j, bigLocalPower ℓ κ (v j (x.2 j)) := by
  obtain ⟨n,hx⟩ := eventually_atTop.mp x.1.property
  have hs : x.1 ∈ bigStage R n := hx
  have he : ∀ i, ∀ z ∈ R i, bigLocalPower ℓ κ (u i z) = 1 := by
    intro i z hz
    simp [big_local_power_exp,h0 i z hz]
  rw [big_local_power_add,big_local_power_sum ℓ κ (fun j => v j (x.2 j)),
    tsum_eq_sum_of_mem_referenceCylinder (p := fun i (y : ↥(restrictedSpace R)) => y.val i) h0 hs,
    big_stage_product (fun i z => bigLocalPower ℓ κ (u i z)) he hs,big_local_power_sum]

theorem big_projected_sum (x : ↥(restrictedSpace R) × (∀ j, Z j)) :
    bigHeightProjection ℓ κ ((∑' i, u i (x.1.val i)) + ∑ j, v j (x.2 j)) =
      (∑' i, bigHeightProjection ℓ κ (u i (x.1.val i))) +
        ∑ j, bigHeightProjection ℓ κ (v j (x.2 j)) := by
  obtain ⟨n,hx⟩ := eventually_atTop.mp x.1.property
  have hs : x.1 ∈ bigStage R n := hx
  let p := fun i (y : ↥(restrictedSpace R)) => y.val i
  have he : ∀ i, ∀ z ∈ R i, bigHeightProjection ℓ κ (u i z) = 0 := by
    intro i z hz
    rw [h0 i z hz,map_zero]
  rw [tsum_eq_sum_of_mem_referenceCylinder (p := p) h0 hs,
    tsum_eq_sum_of_mem_referenceCylinder (p := p)
      (u := fun i z => bigHeightProjection ℓ κ (u i z)) he hs,map_add,map_sum,map_sum]

end Manin
