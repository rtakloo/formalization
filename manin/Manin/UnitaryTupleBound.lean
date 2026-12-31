import Manin.UnitaryTupleDivision

namespace Manin
open Filter Topology IsDedekindDomain NumberField
open scoped Classical nonZeroDivisors

variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
variable (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)

theorem unitary_boxes_card (c : UnitaryLabels q) (X : ι → ℝ) :
    ((unitaryBoxes q I c X).card : ℝ) = ∏ i, ((unitaryRayBox (q i) (c i) (I i) (X i)).card : ℝ) := by
  rw [unitaryBoxes,Fintype.card_piFinset,Nat.cast_prod]

private theorem all_pop (c : UnitaryLabels q) (X : ι → ℝ) :
    unitaryPopulation q I (fun _ => True) c X = ((unitaryBoxes q I c X).card : ℝ) := by
  unfold unitaryPopulation
  congr 2
  ext; simp

theorem unitary_boxes_limit {a b : ι → ℝ}
    (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i))
    (hi : ∀ i, UnitaryInterval (I i) (a i) (b i)) :
    UnitaryLimit q I (fun _ => True) (unitaryBoxMain q a b) := by
  intro c
  simp only [all_pop,unitary_boxes_card,unitaryVolume,
    ← Finset.prod_div_distrib,unitaryBoxMain]
  refine tendsto_finset_prod _ fun i _ => ?_
  apply (unitary_ray_interval (h i) (hi i) (c i)).comp (f := fun X : ι → ℝ => X i)
  exact tendsto_atTop.2 fun y => (eventually_ge_atTop (fun _ : ι => y)).mono fun _ hy => hy i

theorem unitary_box_main_pos {a b : ι → ℝ}
    (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → 0 < fullZetaResidue (K i))
    (hi : ∀ i, UnitaryInterval (I i) (a i) (b i)) :
    0 < unitaryBoxMain q a b :=
  Finset.prod_pos fun i _ => mul_pos (unitaryRayDensity_pos _ (h i)) (sub_pos.mpr (hi i).2.1)

theorem unitary_boxes_bound (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : UnitaryLabels q) (X : ι → ℝ), (∀ i, 0 < X i) →
      ((unitaryBoxes q I c X).card : ℝ) ≤ C * unitaryVolume X := by
  choose B hb he using fun i => unitary_ray_linear (h i)
  refine ⟨∏ i, B i * 2, Finset.prod_pos fun i _ => mul_pos (hb i) zero_lt_two, ?_⟩
  intro c X hx
  rw [unitary_boxes_card,unitaryVolume,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
  rw [mul_assoc]
  exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans
    (he i _ (mul_pos zero_lt_two (hx i)))

theorem unitary_volume_pos {X : ι → ℝ} (hx : ∀ i, 0 < X i) : 0 < unitaryVolume X :=
  Finset.prod_pos fun i _ => hx i

def UnitaryLinear (C : ℝ) : Prop :=
  ∀ (c : UnitaryLabels q) (X : ι → ℝ), (∀ i, 0 < X i) →
    ((unitaryBoxes q I c X).card : ℝ) ≤ C * unitaryVolume X

theorem unitary_div_bound {C : ℝ} (h : UnitaryLinear q I C)
    (D : UnitaryTuple q) (c : UnitaryLabels q) (X : ι → ℝ) (hx : ∀ i, 0 < X i) :
    unitaryPopulation q I (fun J => ∀ i, (D i).val ∣ (J i).val) c X ≤
      C * unitaryVolume X / unitaryTupleNorm q D := by
  have hp (i : ι) : 0 < unitaryDivScale q D X i :=
    div_pos (hx i) (zero_lt_one.trans_le (one_le_idealNorm _))
  have ht := unitary_population_division q I D (fun _ => True) c X
  simp only [and_true] at ht
  rw [ht,all_pop, mul_div_assoc,← unitary_div_volume]
  exact h _ _ hp

end Manin
