import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! §3, Lemma 3.2, Steps 2 and 3. One exceptional normal residue
accounts for the higher-order lifts. On the first-order parts the
phase integral is the common lift mass times a finite phase sum. -/

namespace Manin

open MeasureTheory Set
open scoped ENNReal

variable {Y A U : Type*} [MeasurableSpace Y] {μ : Measure Y} {C : Set Y}
    {T : Finset A} {E : A → Set Y} {χ : Y → ℂ} {θ : A → ℂ}
    {L q : ℝ} {n : ℕ}

/-- Reduction fibers are counted separately, even if their phases agree. -/
theorem integral_lift_cell (hC : C = ⋃ a ∈ T, E a)
    (hm : ∀ a ∈ T, MeasurableSet (E a)) (hd : Set.PairwiseDisjoint (↑T) E)
    (hmass : ∀ a ∈ T, μ.real (E a) = L * (1 - q⁻¹) / q ^ n)
    (hi : Integrable χ μ) (hχ : ∀ a ∈ T, ∀ y ∈ E a, χ y = θ a) :
    (∫ y in C, χ y ∂μ) =
      (L : ℂ) * (1 - ((q⁻¹ : ℝ) : ℂ)) * (∑ a ∈ T, θ a) / (q : ℂ) ^ n := by
  rw [hC, integral_finset_biUnion T hm hd (fun _ _ => hi.integrableOn),
    Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [setIntegral_congr_fun (g := fun _ => θ a) (hm a ha) (hχ a ha),
    setIntegral_const, Complex.real_smul, hmass a ha, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  ring

variable [Fintype U]

/-- The distinguished part has a fraction 1/q of the mass. The other
parts give the first-order lifts. Only the full fiber needs finite mass. -/
theorem measureReal_lift_parts {D : Set Y} {P : U → Set Y} (e : U)
    (hq : (Fintype.card U : ℝ) = q) (hD : D = ⋃ i, P i)
    (hd : Pairwise (fun i j => Disjoint (P i) (P j))) (hm : ∀ i, MeasurableSet (P i))
    (hf : μ D ≠ ⊤) (he : ∀ i, μ.real (P i) = μ.real (P e)) :
    μ.real (P e) = μ.real D * q⁻¹ ∧ μ.real (D \ P e) = μ.real D * (1 - q⁻¹) := by
  have hs (i : U) : P i ⊆ D := by rw [hD]; exact subset_iUnion P i
  haveI : Nonempty U := ⟨e⟩
  have hq0 : q ≠ 0 := hq ▸ Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htot : μ.real D = q * μ.real (P e) := by
    rw [hD, measureReal_iUnion_fintype (f := P) hd hm
      (fun i => measure_ne_top_of_subset (hs i) hf)]
    exact (Finset.sum_congr rfl (fun i _ => he i)).trans (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hq])
  have hpart : μ.real (P e) = μ.real D * q⁻¹ := by
    rw [htot, mul_comm q, mul_assoc, mul_inv_cancel₀ hq0, mul_one]
  exact ⟨hpart, by rw [measureReal_diff (hs e) (hm e) hf, hpart, mul_sub, mul_one]⟩

/-- Combine the equal normal parts with a mass L/q^n for each full
residue fiber. Disjointness of the full fibers passes to the complements. -/
theorem integral_lift_cell_of_equal_parts {D : A → Set Y} {P : A → U → Set Y}
    (e : A → U) (hq : (Fintype.card U : ℝ) = q)
    (hC : C = ⋃ a ∈ T, D a \ P a (e a))
    (hD : ∀ a ∈ T, D a = ⋃ i, P a i) (hd : Set.PairwiseDisjoint (↑T) D)
    (hparts : ∀ a ∈ T, Pairwise (fun i j => Disjoint (P a i) (P a j)))
    (hm : ∀ a ∈ T, ∀ i, MeasurableSet (P a i)) (hf : ∀ a ∈ T, μ (D a) ≠ ⊤)
    (he : ∀ a ∈ T, ∀ i, μ.real (P a i) = μ.real (P a (e a)))
    (hmass : ∀ a ∈ T, μ.real (D a) = L / q ^ n)
    (hi : Integrable χ μ) (hχ : ∀ a ∈ T, ∀ y ∈ D a \ P a (e a), χ y = θ a) :
    (∫ y in C, χ y ∂μ) =
      (L : ℂ) * (1 - ((q⁻¹ : ℝ) : ℂ)) * (∑ a ∈ T, θ a) / (q : ℂ) ^ n := by
  refine integral_lift_cell (E := fun a => D a \ P a (e a)) hC ?_ ?_ ?_ hi hχ
  · intro a ha
    have hmeas : MeasurableSet (D a) := by
      rw [hD a ha]
      exact MeasurableSet.iUnion (hm a ha)
    exact hmeas.diff (hm a ha (e a))
  · intro a ha b hb hab
    exact (hd ha hb hab).mono diff_subset diff_subset
  · intro a ha
    rw [(measureReal_lift_parts (e a) hq (hD a ha) (hparts a ha) (hm a ha)
      (hf a ha) (he a ha)).2, hmass a ha]
    ring

end Manin
