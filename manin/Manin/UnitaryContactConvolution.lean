import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity

/-! Provisional A136. §§29, 31–32, v1 lines 6769–6789, 7246–7258,
7392–7394, 7481–7485 and 7494–7515. The right subgroup projection acts
on the ordered convolution. Inverting the product puts the subgroup on
the left of the contact. The pointwise flattening estimate is an input. -/

namespace Manin

open Finset
open scoped Classical

variable {G C : Type} [Group G] [Fintype G] [Fintype C] [MulAction G C] {n : ℕ}

/-- The block order is significant in a noncommutative group. -/
def unitaryContactProduct (x : Fin n → G) : G := (List.ofFn x).prod

/-- Ordered convolution of the individually normalized block weights. -/
noncomputable def unitaryContactConvolution (ν : Fin n → G → ℝ) (g : G) : ℝ :=
  ∑ x : {x : Fin n → G // unitaryContactProduct x = g},
    ∏ b, ν b (x.val b) / (∑ t, ν b t)

/-- Right convolution with normalized counting measure on the subgroup. -/
noncomputable def unitaryContactProjection (H : Subgroup G) (μ : G → ℝ) (g : G) : ℝ :=
  (∑ h : H, μ (g * (h : G)⁻¹)) / Fintype.card H

private theorem orbit_average_aux {K : Type} [Group K] [Fintype K] [MulAction K C]
    [MulAction.IsPretransitive K C] (c : C) (f : C → ℝ) :
    (∑ h : K, f (h • c)) / Fintype.card K = (∑ d, f d) / Fintype.card C := by
  letI : Nonempty C := ⟨c⟩
  have hconst (d : C) : ∑ h : K, f (h • d) = ∑ h : K, f (h • c) := by
    obtain ⟨k, rfl⟩ := MulAction.exists_smul_eq K c d
    simp only [← mul_smul]
    exact Equiv.sum_comp (Equiv.mulRight k) (fun h ↦ f (h • c))
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  calc
    _ = ∑ d : C, ∑ h : K, f (h • d) := by
      simp_rw [hconst]
      simp [mul_comm]
    _ = _ := by
      rw [sum_comm]
      calc
        _ = ∑ _h : K, ∑ d, f d := sum_congr rfl fun h _ ↦
          Equiv.sum_comp (MulAction.toPerm h) f
        _ = _ := by simp [mul_comm]

/-- Every right translate of the subgroup gives the uniform contact average
after inversion, with an arbitrary fixed initial multiplier. -/
theorem unitary_contact_coset_average (H : Subgroup G) [MulAction.IsPretransitive H C]
    (y g : G) (c : C) (f : C → ℝ) :
    (∑ h : H, f ((y * (g * h))⁻¹ • c)) / Fintype.card H = (∑ d, f d) / Fintype.card C := by
  rw [← orbit_average_aux (K := H) ((y * g)⁻¹ • c) f]
  congr 1
  rw [← Equiv.sum_comp (Equiv.inv H) (fun h ↦ f (h • ((y * g)⁻¹ • c)))]
  simp only [Equiv.inv_apply, ← mul_assoc, mul_inv_rev, mul_smul]
  rfl

private theorem projection_sum_aux (H : Subgroup G) (μ F : G → ℝ) :
    ∑ g, unitaryContactProjection H μ g * F g =
      ∑ g, μ g * ((∑ h : H, F (g * h)) / Fintype.card H) := by
  simp only [unitaryContactProjection, div_mul_eq_mul_div, ← sum_div, ← mul_div_assoc,
    sum_mul, mul_sum]
  congr 1
  rw [sum_comm, sum_comm (f := fun g (h : H) ↦ μ g * F (g * h))]
  refine sum_congr rfl fun h _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.mulRight (h : G)) (fun g ↦ μ (g * (h : G)⁻¹) * F g)]
  simp

private theorem contact_flat_bound_aux (H : Subgroup G) [MulAction.IsPretransitive H C]
    (μ : G → ℝ) (y : G) (c : C) (f : C → ℝ) (e : ℝ)
    (hm : ∑ g, μ g = 1) (hf : ∀ d, 0 ≤ f d)
    (hflat : ∀ g, |μ g - unitaryContactProjection H μ g| ≤ e / Fintype.card G) :
    ∑ g, μ g * f ((y * g)⁻¹ • c) ≤ (1 + e) * ((∑ d, f d) / Fintype.card C) := by
  let F := fun g : G ↦ f ((y * g)⁻¹ • c)
  let A := (∑ d, f d) / Fintype.card C
  have havg : ∑ g, unitaryContactProjection H μ g * F g = A := by
    rw [projection_sum_aux]
    simp_rw [F, unitary_contact_coset_average H y, ← sum_mul, hm, one_mul, A]
  have hfull : ∑ g, F g = (Fintype.card G : ℝ) * A := by
    have h := projection_sum_aux H (fun _ ↦ (1 : ℝ)) F
    simp only [F, unitary_contact_coset_average H y, one_mul, unitaryContactProjection,
      sum_const, card_univ, nsmul_eq_mul, mul_one, div_self (show (Fintype.card H : ℝ) ≠ 0 by
        positivity)] at h
    exact h
  calc
    _ ≤ ∑ g, (unitaryContactProjection H μ g + e / Fintype.card G) * F g :=
      sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_right
        (sub_le_iff_le_add'.mp ((le_abs_self _).trans (hflat g))) (hf _)
    _ = _ := by
      simp_rw [add_mul, sum_add_distrib, ← mul_sum, havg, hfull]
      rw [← mul_assoc, div_mul_cancel₀ _ (by positivity), one_mul]

private theorem normalized_contact_sum_aux (ν : Fin n → G → ℝ) (F : G → ℝ)
    (hm : ∀ b, 0 < ∑ g, ν b g) :
    (∑ x : Fin n → G, (∏ b, ν b (x b)) * F (unitaryContactProduct x)) =
      (∏ b, ∑ g, ν b g) * ∑ g, unitaryContactConvolution ν g * F g := by
  unfold unitaryContactConvolution
  simp_rw [sum_mul, mul_sum]
  rw [← Fintype.sum_fiberwise unitaryContactProduct
    (fun x ↦ (∏ b, ν b (x b)) * F (unitaryContactProduct x))]
  refine sum_congr rfl fun g _ ↦ sum_congr rfl fun x _ ↦ ?_
  rw [x.property, ← mul_assoc, prod_div_distrib, mul_div_cancel₀ _ (prod_pos fun b _ ↦ hm b).ne']

/-- The inner weighted sum in §32, including the case of a discarded block. -/
theorem unitary_contact_convolution_bound (H : Subgroup G) [MulAction.IsPretransitive H C]
    (ν : Fin n → G → ℝ) (y : G) (c : C) (f : C → ℝ) (e : ℝ)
    (hν : ∀ b g, 0 ≤ ν b g) (hmass : ∀ b, ∑ g, ν b g ≤ 1)
    (hf : ∀ d, 0 ≤ f d) (he : 0 ≤ e)
    (hflat : (∀ b, 0 < ∑ g, ν b g) → ∀ g,
      |unitaryContactConvolution ν g - unitaryContactProjection H (unitaryContactConvolution ν) g|
        ≤ e / Fintype.card G) :
    ∑ x : Fin n → G, (∏ b, ν b (x b)) * f ((y * unitaryContactProduct x)⁻¹ • c) ≤
      (1 + e) * ((∑ d, f d) / Fintype.card C) := by
  have hpos (b) : 0 ≤ ∑ g, ν b g := sum_nonneg fun g _ ↦ hν b g
  have hr : 0 ≤ (1 + e) * ((∑ d, f d) / Fintype.card C) :=
    mul_nonneg (by positivity) (div_nonneg (sum_nonneg fun d _ ↦ hf d) (by positivity))
  by_cases hm : ∀ b, 0 < ∑ g, ν b g
  · have hprob : ∑ g, unitaryContactConvolution ν g = 1 := by
      unfold unitaryContactConvolution
      rw [Fintype.sum_fiberwise unitaryContactProduct
        (fun x ↦ ∏ b, ν b (x b) / (∑ t, ν b t)), ← Fintype.prod_sum
          (fun b g ↦ ν b g / (∑ t, ν b t))]
      simp_rw [← sum_div, fun b ↦ div_self (hm b).ne', prod_const_one]
    rw [normalized_contact_sum_aux ν (fun g ↦ f ((y * g)⁻¹ • c)) hm]
    exact (mul_le_mul_of_nonneg_left
      (contact_flat_bound_aux H _ y c f e hprob hf (hflat hm))
      (prod_nonneg fun b _ ↦ hpos b)).trans
        (mul_le_of_le_one_left hr (prod_le_one (fun b _ ↦ hpos b) fun b _ ↦ hmass b))
  · obtain ⟨b, hb⟩ := not_forall.mp hm
    have hz (g) : ν b g = 0 := le_antisymm
      ((single_le_sum (fun t _ ↦ hν b t) (mem_univ g)).trans (le_of_not_gt hb)) (hν b g)
    simpa only [fun x : Fin n → G ↦ prod_eq_zero (f := fun i ↦ ν i (x i)) (mem_univ b) (hz (x b)),
      zero_mul, sum_const_zero] using hr

/-- Average over the last contacts and then the records. The record can
include the prime and the frozen frame. Each record has its own last-contact
weights and contact spaces. The bound on the weighted means is uniform. -/
theorem unitary_contact_record_bound {R : Type} [Fintype R]
    {L : R → Type} [∀ r, Fintype (L r)]
    {K : R → Type} [∀ r, Group (K r)] [∀ r, Fintype (K r)]
    {D : ∀ r, L r → Type} [∀ r a, Fintype (D r a)] [∀ r a, MulAction (K r) (D r a)]
    (H : ∀ r, Subgroup (K r)) [∀ r a, MulAction.IsPretransitive (H r) (D r a)]
    (ν : ∀ r, Fin n → K r → ℝ) (y : ∀ r, K r) (c : ∀ r a, D r a)
    (f : ∀ r a, D r a → ℝ) (w : R → ℝ) (ξ : ∀ r, L r → ℝ) (e B : ℝ)
    (hν : ∀ r b g, 0 ≤ ν r b g) (hmass : ∀ r b, ∑ g, ν r b g ≤ 1)
    (hf : ∀ r a d, 0 ≤ f r a d) (he : 0 ≤ e)
    (hflat : ∀ r, (∀ b, 0 < ∑ g, ν r b g) → ∀ g,
      |unitaryContactConvolution (ν r) g -
        unitaryContactProjection (H r) (unitaryContactConvolution (ν r)) g|
        ≤ e / Fintype.card (K r))
    (hw : ∀ r, 0 ≤ w r) (hwSum : ∑ r, w r = 1)
    (hξ : ∀ r a, 0 ≤ ξ r a)
    (hB : ∀ r, ∑ a, ξ r a * ((∑ d, f r a d) / Fintype.card (D r a)) ≤ B) :
    ∑ r, w r * ∑ a, ξ r a * ∑ x : Fin n → K r,
      (∏ b, ν r b (x b)) * f r a ((y r * unitaryContactProduct x)⁻¹ • c r a) ≤ (1 + e) * B := by
  calc
    _ ≤ ∑ r, w r * ((1 + e) * B) := by
      refine sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (hw r)
      calc
        _ ≤ ∑ a, ξ r a * ((1 + e) * ((∑ d, f r a d) / Fintype.card (D r a))) :=
          sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
            (unitary_contact_convolution_bound (H r) (ν r) (y r) (c r a) (f r a) e
              (hν r) (hmass r) (hf r a) he (hflat r)) (hξ r a)
        _ ≤ _ := by
          simp_rw [mul_left_comm (ξ r _) (1 + e), ← mul_sum]
          exact mul_le_mul_of_nonneg_left (hB r) (by positivity)
    _ = _ := by rw [← sum_mul, hwSum, one_mul]

end Manin
