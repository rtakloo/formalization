import Manin.UnitaryMarkFixed

/-! §19, Lemma 19.2(2). The first domination bound for nonnegative tests.
The two lists index the used and unused windows. Only the used primes
are divided out. The test may include local factors. -/

namespace Manin

open NumberField Filter
open scoped Classical nonZeroDivisors

variable {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] {K : ι → Type}
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] {S : Finset ℕ}
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)
    (w : UnitaryMarkWindows K S α) (v : UnitaryMarkWindows K S β)
    (c : UnitaryLabels q) (X : ι → ℝ)

/-- Each list of admissible marks has equal weight over a fixed tuple. -/
noncomputable def unitaryHitWeight (J : UnitaryTuple q) : ℝ :=
  ∏ a, (unitaryMarkN q w J a : ℝ)⁻¹

def UnitaryHalfHits (J : UnitaryTuple q) : Prop :=
  ∀ a, unitaryMarkM w a / 2 ≤ (unitaryMarkN q w J a : ℝ)

/-- Evaluate a residual test on an original tuple by removing its used marks. -/
noncomputable def unitaryHitTest (x : UnitaryMarkChoice w)
    (F : UnitaryTuple q → ℝ) (J : UnitaryTuple q) : ℝ :=
  if h : ∃ M, unitaryTimes q (unitaryMarkDivisor q w x) M = J then F h.choose else 0

/-- The two lists range independently over their hitting primes. The test
uses only the first list and the tuple after removing that list. -/
noncomputable def unitaryHitAverage (F : UnitaryMarkChoice w → UnitaryTuple q → ℝ) : ℝ :=
  (∑ J ∈ (unitaryBoxes q I c X).filter (unitaryFree q),
    if UnitaryHalfHits q w J ∧ UnitaryHalfHits q v J then
      ∑ x ∈ unitaryMarkChoices q w J, ∑ _y ∈ unitaryMarkChoices q v J,
        unitaryHitWeight q w J * unitaryHitWeight q v J * unitaryHitTest q w x (F x) J
    else 0) / unitaryPopulation q I (unitaryFree q) c X

/-- The unused list has mass one on the half-hit event, including for
an empty list. -/
theorem unitary_hit_weight_sum (hw : ∀ a, (w.window a).Nonempty)
    (J : UnitaryTuple q) (hJ : UnitaryHalfHits q w J) :
    ∑ _x ∈ unitaryMarkChoices q w J, unitaryHitWeight q w J = 1 := by
  rw [Finset.sum_const, nsmul_eq_mul, unitary_mark_choices_card, Nat.cast_prod,
    unitaryHitWeight, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun a _ ↦ mul_inv_cancel₀
    ((half_pos (unitary_mark_m_pos w a (hw a))).trans_le (hJ a)).ne'

/-- Sum out the unused list while retaining the event and the exact used
divisors. -/
theorem unitary_hit_forget (hv : ∀ b, (v.window b).Nonempty)
    (F : UnitaryMarkChoice w → UnitaryTuple q → ℝ) :
    unitaryHitAverage q I w v c X F =
      (∑ J ∈ (unitaryBoxes q I c X).filter (unitaryFree q),
        if UnitaryHalfHits q w J ∧ UnitaryHalfHits q v J then
          ∑ x ∈ unitaryMarkChoices q w J, unitaryHitWeight q w J * unitaryHitTest q w x (F x) J
        else 0) / unitaryPopulation q I (unitaryFree q) c X := by
  unfold unitaryHitAverage
  congr 1
  apply Finset.sum_congr rfl
  intro J _
  split
  · rename_i hJ
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_mul, ← Finset.mul_sum, unitary_hit_weight_sum q v hv J hJ.2, mul_one]
  · rfl

private theorem hit_weight_le (hw : ∀ a, (w.window a).Nonempty)
    (J : UnitaryTuple q) (hJ : UnitaryHalfHits q w J) :
    unitaryHitWeight q w J ≤ 2 ^ Fintype.card α * unitaryMarkWeight w := by
  rw [unitaryHitWeight, unitaryMarkWeight, ← Finset.card_univ, ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) fun a _ ↦ ?_
  rw [← div_eq_mul_inv, ← inv_div]
  exact inv_le_inv₀ ((half_pos (unitary_mark_m_pos w a (hw a))).trans_le (hJ a))
    (half_pos (unitary_mark_m_pos w a (hw a))) |>.mpr (hJ a)

theorem unitary_hit_test_times (x : UnitaryMarkChoice w)
    (F : UnitaryTuple q → ℝ) (M : UnitaryTuple q) :
    unitaryHitTest q w x F (unitaryTimes q (unitaryMarkDivisor q w x) M) = F M := by
  have h : ∃ N, unitaryTimes q (unitaryMarkDivisor q w x) N =
      unitaryTimes q (unitaryMarkDivisor q w x) M := ⟨M, rfl⟩
  rw [unitaryHitTest, dif_pos h, unitary_times_inj q _ h.choose_spec]

/-- Dropping the event is valid for a nonnegative test. The cost depends
only on the number of retained windows. -/
theorem unitary_hit_marked_bound (hw : ∀ a, (w.window a).Nonempty)
    (hv : ∀ b, (v.window b).Nonempty)
    (F : UnitaryMarkChoice w → UnitaryTuple q → ℝ) (hF : ∀ x M, 0 ≤ F x M) :
    unitaryHitAverage q I w v c X F ≤ 2 ^ Fintype.card α *
      unitaryMarkedMeasure q I w c X (fun x ↦ unitaryHitTest q w x (F x)) := by
  rw [unitary_hit_forget q I w v c X hv, unitaryMarkedMeasure, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun J _ ↦ ?_
  rw [Finset.mul_sum]
  have hf (x : UnitaryMarkChoice w) : 0 ≤ unitaryHitTest q w x (F x) J := by
    unfold unitaryHitTest
    split
    · exact hF _ _
    · exact le_rfl
  split
  · rename_i hJ
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hit_weight_le q w hw J hJ.1) (hf x)
  · refine Finset.sum_nonneg fun x _ ↦ mul_nonneg (by positivity) (mul_nonneg ?_ (hf x))
    exact Finset.prod_nonneg fun a _ ↦ inv_nonneg.mpr (unitary_mark_m_pos w a (hw a)).le

variable (hs : ∀ i, UnitaryRaySupport (q i) S)

/-- The divided test is averaged on the entire squarefree box with translated
classes and exact scales. -/
noncomputable def unitaryUsedAverage (F : UnitaryMarkChoice w → UnitaryTuple q → ℝ)
    (x : UnitaryMarkChoice w) : ℝ :=
  let D := unitaryMarkDivisor q w x
  unitaryMarkAverage q I (unitaryDivClass q D c) (unitaryDivScale q D X) (F x)

/-- With no used windows the right-hand average is the original one. -/
theorem unitary_used_empty [IsEmpty α] (F : UnitaryMarkChoice w → UnitaryTuple q → ℝ) :
    (∑ x : UnitaryMarkChoice w, unitaryMarkProbability w x * unitaryUsedAverage q I w c X F x) =
      unitaryMarkAverage q I c X (F (fun a ↦ isEmptyElim a)) := by
  let x : UnitaryMarkChoice w := fun a ↦ isEmptyElim a
  have hP : unitaryMarkPrimes w x = ∅ := by
    ext p
    simp [unitary_mem_mark_primes]
  letI : IsEmpty ↥(unitaryMarkPrimes w x) :=
    ⟨fun p ↦ by simpa [hP] using p.property⟩
  have hd (i : ι) : (unitaryMarkDivisor q w x i).val = 1 := by
    simp [unitaryMarkDivisor, unitaryPrescription, Finset.univ_eq_empty]
  have hc : unitaryDivClass q (unitaryMarkDivisor q w x) c = c := by
    funext i
    have he : narrowClass (unitaryMarkDivisor q w x i) = 1 :=
      congrArg narrowClass (Subtype.ext (hd i))
    rw [unitaryDivClass, he, inv_one, one_mul]
  have hy : unitaryDivScale q (unitaryMarkDivisor q w x) X = X := by
    funext i
    simp [unitaryDivScale, idealNorm, hd]
  rw [Finset.sum_eq_single x]
  · dsimp only [unitaryUsedAverage]
    rw [hc, hy]
    simp [unitaryMarkProbability, x]
  · exact fun y _ h ↦ (h (funext fun a ↦ isEmptyElim a)).elim
  · exact fun h ↦ (h (Finset.mem_univ x)).elim

private theorem divided_bound (x : UnitaryMarkChoice w) (F : UnitaryTuple q → ℝ)
    (hF : ∀ M, 0 ≤ F M) :
    let D := unitaryMarkDivisor q w x
    let e := unitaryDivClass q D c
    let Y := unitaryDivScale q D X
    (∑ M ∈ (unitaryBoxes q I e Y).filter (unitaryFree q),
      unitaryMarkTest q w x (unitaryHitTest q w x F) M) ≤
      unitaryPopulation q I (unitaryFree q) e Y * unitaryMarkAverage q I e Y F := by
  dsimp only
  let D := unitaryMarkDivisor q w x
  let B := (unitaryBoxes q I (unitaryDivClass q D c) (unitaryDivScale q D X)).filter (unitaryFree q)
  change (∑ M ∈ B, _) ≤ (B.card : ℝ) * ((∑ M ∈ B, F M) / B.card)
  by_cases hB : B.card = 0
  · simp [Finset.card_eq_zero.mp hB]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hB)]
  refine Finset.sum_le_sum fun M _ ↦ ?_
  unfold unitaryMarkTest
  split
  · exact (unitary_hit_test_times q w x F M).le
  · exact hF M

variable {a b : ι → ℝ}
    (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i))
    (hp : ∀ i, 2 ≤ Module.finrank ℚ (K i) → 0 < fullZetaResidue (K i))
    (hi : ∀ i, UnitaryInterval (I i) (a i) (b i))

include h hp hi hs in
/-- A count ratio bound uniform in the divisor and in both classes. Only
the original scales must be large. -/
theorem unitary_hit_ratio_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X in atTop, ∀ (c e : UnitaryLabels q) (D : UnitaryTuple q),
      unitaryPopulation q I (unitaryFree q) e (unitaryDivScale q D X) /
        unitaryPopulation q I (unitaryFree q) c X ≤ C * (unitaryTupleNorm q D : ℝ)⁻¹ := by
  obtain ⟨B, hB, hb⟩ := unitary_boxes_bound q I h
  let r := unitaryScalar q a b S / 2
  have hr : 0 < r := half_pos (unitary_scalar_pos q I hp hi S)
  refine ⟨B / r, div_pos hB hr, ?_⟩
  filter_upwards [unitary_scalar_lower q I h hp hi hs,
    eventually_ge_atTop (fun _ : ι ↦ (1 : ℝ))] with X hl hX
  intro c e D
  have hx (i : ι) : 0 < X i := zero_lt_one.trans_le (hX i)
  have hv := unitary_volume_pos hx
  have hy (i : ι) : 0 < unitaryDivScale q D X i :=
    div_pos (hx i) (zero_lt_one.trans_le (one_le_idealNorm _))
  have hn : 0 < (unitaryTupleNorm q D : ℝ) := Nat.cast_pos.mpr (unitary_tuple_norm_pos q D)
  have hu : unitaryPopulation q I (unitaryFree q) e (unitaryDivScale q D X) ≤
      B * (unitaryVolume X / unitaryTupleNorm q D) := by
    rw [← unitary_div_volume]
    exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (hb e _ hy)
  calc
    _ ≤ B * (unitaryVolume X / unitaryTupleNorm q D) / (r * unitaryVolume X) :=
      div_le_div₀ (mul_nonneg hB.le (div_nonneg hv.le hn.le)) hu (mul_pos hr hv) (hl c).le
    _ = B / r * (unitaryTupleNorm q D : ℝ)⁻¹ := by
      field_simp
      ring

include h hp hi hs in
/-- First domination in Lemma 19.2(2). The constant is fixed before the
windows, unused index type, classes and tests are chosen. The empty used
list gives a single undivided average. -/
theorem unitary_hit_domination (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X in atTop, ∀ (c : UnitaryLabels q)
      (α β : Type) [Fintype α] [Fintype β] (w : UnitaryMarkWindows K S α)
      (v : UnitaryMarkWindows K S β), Fintype.card α ≤ k →
      (∀ a, (w.window a).Nonempty) → (∀ b, (v.window b).Nonempty) →
      ∀ F : UnitaryMarkChoice w → UnitaryTuple q → ℝ, (∀ x M, 0 ≤ F x M) →
        unitaryHitAverage q I w v c X F ≤ C * ∑ x : UnitaryMarkChoice w,
          unitaryMarkProbability w x * unitaryUsedAverage q I w c X F x := by
  obtain ⟨B, hB, hb⟩ := unitary_hit_ratio_bound q I hs h hp hi
  refine ⟨2 ^ k * B, mul_pos (pow_pos zero_lt_two _) hB, ?_⟩
  filter_upwards [hb] with X hr
  intro c α β _ _ w v hk hw hv F hF
  refine (unitary_hit_marked_bound q I w v c X hw hv F hF).trans ?_
  rw [unitary_marked_reinsert q I w c X hs, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  let D := unitaryMarkDivisor q w x
  let e := unitaryDivClass q D c
  let Y := unitaryDivScale q D X
  let A := unitaryUsedAverage q I w c X F x
  have ha : 0 ≤ A :=
    div_nonneg (Finset.sum_nonneg fun M _ ↦ hF x M) (Nat.cast_nonneg _)
  have hw' : 0 ≤ unitaryMarkWeight w :=
    Finset.prod_nonneg fun a _ ↦ inv_nonneg.mpr (unitary_mark_m_pos w a (hw a)).le
  have hd := divided_bound q I w c X x (F x) (hF x)
  let N := unitaryPopulation q I (unitaryFree q) c X
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have he : unitaryMarkWeight w * (unitaryTupleNorm q D : ℝ)⁻¹ =
      unitaryMarkProbability w x := by
    rw [unitary_mark_probability, show D = unitaryMarkDivisor q w x from rfl,
      unitary_mark_divisor_norm q w hs x, Nat.cast_prod,
      Finset.prod_inv_distrib]
  calc
    _ ≤ 2 ^ Fintype.card α * (unitaryMarkWeight w *
        (unitaryPopulation q I (unitaryFree q) e Y * A) / N) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd hw') hn) (by positivity)
    _ = 2 ^ Fintype.card α * (unitaryMarkWeight w *
        (unitaryPopulation q I (unitaryFree q) e Y / N) * A) := by ring
    _ ≤ 2 ^ k * (unitaryMarkWeight w * (B * (unitaryTupleNorm q D : ℝ)⁻¹) * A) :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) hk)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hr c e D) hw') ha)
        (mul_nonneg (mul_nonneg hw' (div_nonneg (Nat.cast_nonneg _) hn)) ha) (by positivity)
    _ = 2 ^ k * B * (unitaryMarkProbability w x * A) := by rw [← he]; ring

end Manin
