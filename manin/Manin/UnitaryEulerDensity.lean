import Manin.UnitaryAvoid
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! §19. Absolute convergence and positivity of the sieve constant.
The linear places cancel the first-order terms of the local factors. -/

namespace Manin

open NumberField Finset
open scoped Classical

private theorem product_bounds {α : Type} (s : Finset α) (x : α → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i < 1) :
    1 - (∑ i ∈ s, x i) ≤ ∏ i ∈ s, (1 - x i) ∧
      (1 + ∑ i ∈ s, x i) * ∏ i ∈ s, (1 - x i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h := hx i (mem_insert_self _ _)
    have hs := fun j hj => hx j (mem_insert_of_mem (b := i) hj)
    obtain ⟨hl, hu⟩ := ih hs
    have hsum : 0 ≤ ∑ j ∈ s, x j := sum_nonneg fun j hj => (hs j hj).1
    have hprod : 0 ≤ ∏ j ∈ s, (1 - x j) := prod_nonneg fun j hj => sub_nonneg.mpr (hs j hj).2.le
    rw [sum_insert hi, prod_insert hi]
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h.2.le))
      nlinarith [mul_nonneg h.1 hsum]
    · rw [← mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hprod) hu
      nlinarith [mul_nonneg h.1 hsum]

private theorem sieve_bound {α : Type} (s : Finset α) (x y : α → ℝ) {D p : ℝ}
    (hc : (s.card : ℝ) ≤ D) (hp : 1 < p)
    (hx : ∀ i ∈ s, 0 ≤ y i ∧ y i ≤ x i ∧ x i ≤ p⁻¹ ∧ x i - y i ≤ (p ^ 2)⁻¹) :
    |(1 + ∑ i ∈ s, y i) * (∏ i ∈ s, (1 - x i)) - 1| ≤ (D + D ^ 2) / p ^ 2 := by
  let A := ∑ i ∈ s, y i
  let W := ∑ i ∈ s, x i
  let B := ∏ i ∈ s, (1 - x i)
  have hA : 0 ≤ A := sum_nonneg fun i hi => (hx i hi).1
  have hAW : A ≤ W := sum_le_sum fun i hi => (hx i hi).2.1
  have hx' (i) (hi : i ∈ s) : 0 ≤ x i ∧ x i < 1 :=
    ⟨(hx i hi).1.trans (hx i hi).2.1, (hx i hi).2.2.1.trans_lt (inv_lt_one_of_one_lt₀ hp)⟩
  have hB : 0 ≤ B := prod_nonneg fun i hi => sub_nonneg.mpr (hx' i hi).2.le
  obtain ⟨hl, hu⟩ := product_bounds s x hx'
  have h₁ : (1 + A) * B ≤ 1 := (mul_le_mul_of_nonneg_right
    (add_le_add_left hAW 1) hB).trans hu
  have h₂ : (1 + A) * (1 - W) ≤ (1 + A) * B :=
    mul_le_mul_of_nonneg_left hl (by positivity)
  have hp' : 0 < p := zero_lt_one.trans hp
  have hW : W ≤ D * p⁻¹ := by
    have h := sum_le_card_nsmul s x p⁻¹ fun i hi => (hx i hi).2.2.1
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  have hE : W - A ≤ D * (p ^ 2)⁻¹ := by
    unfold W A
    rw [← sum_sub_distrib]
    have h := sum_le_card_nsmul s (fun i => x i - y i) (p ^ 2)⁻¹ fun i hi => (hx i hi).2.2.2
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  have hQ : A * W ≤ (D * p⁻¹) * (D * p⁻¹) :=
    mul_le_mul (hAW.trans hW) hW (hA.trans hAW) (hA.trans (hAW.trans hW))
  change |(1 + A) * B - 1| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
  calc
    _ ≤ W - A + A * W := by linarith only [h₂]
    _ ≤ _ := (add_le_add hE hQ).trans_eq (by rw [div_eq_mul_inv, ← inv_pow]; ring)

variable {ι : Type} [Fintype ι] (K : ι → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]

theorem unitary_sieve_factor_pos (p : ℕ) : 0 < unitarySieveFactor K p := by
  unfold unitarySieveFactor
  exact mul_pos (by positivity) (prod_pos fun i _ => inv_pos.mpr (unitary_local_zeta_pos _ _))

theorem unitary_sieve_factor_bound {p : ℕ} (hp : p.Prime) :
    let D : ℝ := ∑ i, (Module.finrank ℚ (K i) : ℝ)
    |unitarySieveFactor K p - 1| ≤ (D + D ^ 2) / (p : ℝ) ^ 2 := by
  let x := fun v : UnitaryPlace K => (unitaryPlaceNorm v : ℝ)⁻¹
  let y := fun v : UnitaryPlace K => if unitaryPlaceNorm v = p then (p : ℝ)⁻¹ else 0
  have h₁ : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have h₂ : 0 < (p : ℝ) := zero_lt_one.trans h₁
  have he : (unitaryLinearPlaces K p).card / (p : ℝ) = ∑ v ∈ unitaryPlaces K p, y v := by
    simp only [y, ← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv, unitaryLinearPlaces]
  dsimp only
  rw [unitarySieveFactor, ← unitary_places_product, he]
  refine sieve_bound (unitaryPlaces K p) x y (by exact_mod_cast unitary_places_card K p) h₁ ?_
  intro v hv
  have hN : (p : ℝ) ≤ unitaryPlaceNorm v := by
    rw [← unitary_mem_places.mp hv]
    exact rationalPrimeBelow_le_absNorm v.2
  have hle : x v ≤ (p : ℝ)⁻¹ := inv_anti₀ h₂ hN
  by_cases hh : unitaryPlaceNorm v = p
  · have hxy : x v = (p : ℝ)⁻¹ := by rw [show x v = (unitaryPlaceNorm v : ℝ)⁻¹ from rfl, hh]
    simp only [y, if_pos hh, hxy, sub_self, le_refl, true_and]
    exact ⟨by positivity, by positivity⟩
  · have hsq : (p : ℝ) ^ 2 ≤ unitaryPlaceNorm v := by
      exact_mod_cast (unitary_place_norm_cases hp hv).resolve_left hh
    unfold y
    rw [if_neg hh, sub_zero]
    exact ⟨le_rfl, by unfold x; positivity, hle, inv_anti₀ (by positivity) hsq⟩

theorem unitary_sieve_product (S : Finset ℕ) :
    ∃ C : ℝ, 0 < C ∧ HasProd (fun p : {p : ℕ // p.Prime ∧ p ∉ S} =>
      unitarySieveFactor K p.val) C := by
  let T := {p : ℕ // p.Prime ∧ p ∉ S}
  let D : ℝ := ∑ i, (Module.finrank ℚ (K i) : ℝ)
  let f := fun p : T => unitarySieveFactor K p.val
  have hs : Summable (fun p : T => f p - 1) := by
    have h := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).comp_injective
      (Subtype.val_injective (p := fun p : ℕ => p.Prime ∧ p ∉ S))
    refine Summable.of_norm_bounded _ (h.mul_left (D + D ^ 2)) fun p => ?_
    rw [Real.norm_eq_abs]
    simpa only [Function.comp_apply, div_eq_mul_inv, f, D] using unitary_sieve_factor_bound K p.property.1
  have ht : Summable (fun p : T => Real.log (f p)) := by
    simpa only [add_sub_cancel] using Real.summable_log_one_add_of_summable hs
  exact ⟨_, Real.exp_pos _, Real.hasProd_of_hasSum_log
    (fun p => unitary_sieve_factor_pos K p.val) ht.hasSum⟩

end Manin
