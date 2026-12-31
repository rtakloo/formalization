import Manin.UnitaryMarkMoments
import Manin.UnitaryDivRatio

/-! Lemma 19.2(1). Fixed windows after any earlier divisions. The marked
measure has an exact count ratio. Forgetting the marks incurs a separate
error controlled by the mean absolute deviation of its density. -/

namespace Manin

open NumberField Filter Topology
open scoped Classical nonZeroDivisors

variable {ι α : Type} [Fintype ι] [Fintype α] {K : ι → Type}
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] {S : Finset ℕ}
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)
    (w : UnitaryMarkWindows K S α) (A : UnitaryTuple q) (c : UnitaryLabels q) (X : ι → ℝ)

/-- The full squarefree average, with all collisions handled inside the test. -/
noncomputable def unitaryMarkAverage (F : UnitaryTuple q → ℝ) : ℝ :=
  (∑ J ∈ (unitaryBoxes q I c X).filter (unitaryFree q), F J) /
    unitaryPopulation q I (unitaryFree q) c X

noncomputable def unitaryMarkL1 : ℝ :=
  unitaryMarkAverage q I c X fun J ↦ |unitaryMarkDensity w q J - 1|

/-- Use this test when the earlier divisors too must be reinserted. -/
noncomputable def unitaryMarkPriorTest (F : UnitaryTuple q → ℝ) (J : UnitaryTuple q) : ℝ :=
  if unitaryFree q (unitaryTimes q A J) then F (unitaryTimes q A J) else 0

omit [Fintype ι] in
/-- Successive class and scale division agree with division by the product. -/
theorem unitary_mark_prior_division (D : UnitaryTuple q) :
    unitaryDivClass q D (unitaryDivClass q A c) = unitaryDivClass q (unitaryTimes q A D) c ∧
    unitaryDivScale q D (unitaryDivScale q A X) = unitaryDivScale q (unitaryTimes q A D) X := by
  constructor
  · funext i
    change (narrowClass (D i))⁻¹ * ((narrowClass (A i))⁻¹ * c i) =
      (narrowClass (A i) * narrowClass (D i))⁻¹ * c i
    rw [mul_inv_rev, mul_assoc]
  · funext i
    simp only [unitaryDivScale, unitaryTimes, idealNorm, narrowMul, map_mul, Nat.cast_mul,
      div_mul_eq_div_div]

/-- A collision with either a current or an earlier mark makes the test zero. -/
theorem unitary_mark_prior_test (hs : ∀ i, UnitaryRaySupport (q i) S)
    (x : UnitaryMarkChoice w) (F : UnitaryTuple q → ℝ) (M : UnitaryTuple q) :
    unitaryMarkTest q w x (unitaryMarkPriorTest q A F) M =
      unitaryMarkPriorTest q (unitaryTimes q A (unitaryMarkDivisor q w x)) F M := by
  let D := unitaryMarkDivisor q w x
  have he : unitaryTimes q A (unitaryTimes q D M) = unitaryTimes q (unitaryTimes q A D) M :=
    funext fun i ↦ Subtype.ext (mul_assoc _ _ _).symm
  dsimp only [D] at he
  unfold unitaryMarkTest unitaryMarkPriorTest
  rw [he]
  split
  · rfl
  · rename_i hn
    symm
    apply if_neg
    intro hf
    rw [← he] at hf
    unfold unitaryFree at hf
    rw [unitary_times_norm] at hf
    have hd : unitaryFree q (unitaryTimes q D M) :=
      hf.squarefree_of_dvd (dvd_mul_left _ _)
    exact hn ((unitary_prescription_free q hs (unitary_mark_eligible w x) _
      (unitary_mark_linear w x) M).mp hd).2

/-- The independent probability of this list of primes. -/
noncomputable def unitaryMarkProbability (x : UnitaryMarkChoice w) : ℝ :=
  ∏ a, 1 / (((x a).val : ℝ) * unitaryMarkM w a)

theorem unitary_mark_probability_nonneg (x : UnitaryMarkChoice w) :
    0 ≤ unitaryMarkProbability w x := by
  refine Finset.prod_nonneg fun a _ ↦ div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _)
    (unitary_mark_m_pos w a ⟨(x a).val, (x a).property⟩).le)

theorem unitary_mark_probability (x : UnitaryMarkChoice w) :
    unitaryMarkProbability w x =
      unitaryMarkWeight w * ∏ p ∈ unitaryMarkPrimes w x, (p : ℝ)⁻¹ := by
  rw [unitaryMarkProbability, unitaryMarkWeight, unitaryMarkPrimes,
    Finset.prod_image (unitary_mark_injective w x).injOn, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ ↦ by rw [one_div, mul_inv, mul_comm]

theorem unitary_mark_probability_sum (hw : ∀ a, (w.window a).Nonempty) :
    ∑ x : UnitaryMarkChoice w, unitaryMarkProbability w x = 1 := by
  simp_rw [unitary_mark_probability, ← Finset.mul_sum]
  exact unitary_mark_first_reciprocal w hw

/-- The average after exactly the current and prior divisions. -/
noncomputable def unitaryMarkDivided (F : UnitaryMarkChoice w → UnitaryTuple q → ℝ)
    (x : UnitaryMarkChoice w) : ℝ :=
  let D := unitaryMarkDivisor q w x
  unitaryMarkAverage q I (unitaryDivClass q D (unitaryDivClass q A c))
    (unitaryDivScale q D (unitaryDivScale q A X)) (unitaryMarkTest q w x (F x))

noncomputable def unitaryMarkRatio (x : UnitaryMarkChoice w) : ℝ :=
  let D := unitaryMarkDivisor q w x
  unitaryRatio q I D (unitaryDivClass q A c) (unitaryDivClass q D (unitaryDivClass q A c))
    (unitaryDivScale q A X)

noncomputable def unitaryMarkLaw (F : UnitaryMarkChoice w → UnitaryTuple q → ℝ) : ℝ :=
  ∑ x : UnitaryMarkChoice w, unitaryMarkProbability w x * unitaryMarkDivided q I w A c X F x

variable (hs : ∀ i, UnitaryRaySupport (q i) S)

private theorem normalize_aux {β : Type} (B : Finset β) (f : β → ℝ) (k n r : ℝ)
    (hr : r ≠ 0) :
    k * (∑ x ∈ B, f x) / n =
      k * r * ((B.card : ℝ) / n / r * ((∑ x ∈ B, f x) / B.card)) := by
  by_cases he : B = ∅
  · simp [he]
  have hc : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mt Finset.card_eq_zero.mp he)
  by_cases hn : n = 0
  · simp [hn]
  field_simp
  ring

include hs in
private theorem mark_term_aux (F : UnitaryMarkChoice w → UnitaryTuple q → ℝ)
    (x : UnitaryMarkChoice w) :
    unitaryMarkWeight w * (∑ M ∈ (unitaryBoxes q I (unitaryDivClass q (unitaryMarkDivisor q w x)
      (unitaryDivClass q A c)) (unitaryDivScale q (unitaryMarkDivisor q w x)
      (unitaryDivScale q A X))).filter (unitaryFree q), unitaryMarkTest q w x (F x) M) /
        unitaryPopulation q I (unitaryFree q) (unitaryDivClass q A c) (unitaryDivScale q A X) =
      unitaryMarkProbability w x * (unitaryMarkRatio q I w A c X x *
        unitaryMarkDivided q I w A c X F x) := by
  let D := unitaryMarkDivisor q w x
  have hn : (∏ i, (idealNorm (D i))⁻¹) = ∏ p ∈ unitaryMarkPrimes w x, (p : ℝ)⁻¹ := by
    rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib]
    simp only [idealNorm, D]
    rw [← Nat.cast_prod, ← Nat.cast_prod]
    exact congrArg (fun n : ℕ ↦ (n : ℝ)⁻¹) (unitary_mark_divisor_norm q w hs x)
  have hp : (∏ i, (idealNorm (D i))⁻¹) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ inv_pos.mpr (zero_lt_one.trans_le (one_le_idealNorm (D i)))).ne'
  rw [unitary_mark_probability, ← hn]
  exact normalize_aux _ _ _ _ _ hp

include hs in
/-- The finite identity holds even if a divided box is empty. -/
theorem unitary_mark_fixed_exact (F : UnitaryMarkChoice w → UnitaryTuple q → ℝ) :
    unitaryMarkedMeasure q I w (unitaryDivClass q A c) (unitaryDivScale q A X) F =
      ∑ x : UnitaryMarkChoice w, unitaryMarkProbability w x *
        (unitaryMarkRatio q I w A c X x * unitaryMarkDivided q I w A c X F x) := by
  rw [unitary_marked_reinsert q I w _ _ hs, Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ ↦ mark_term_aux q I w A c X hs F x

private theorem average_bound_aux (F : UnitaryTuple q → ℝ) (hF : ∀ J, |F J| ≤ 1) :
    |unitaryMarkAverage q I c X F| ≤ 1 := by
  have hn : 0 ≤ unitaryPopulation q I (unitaryFree q) c X := Nat.cast_nonneg _
  rw [unitaryMarkAverage, abs_div, abs_of_nonneg hn]
  refine div_le_one_of_le₀ ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg _)
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, unitaryPopulation] using
    Finset.sum_le_sum (s := (unitaryBoxes q I c X).filter (unitaryFree q)) (fun J _ ↦ hF J)

theorem unitary_mark_divided_bound (F : UnitaryMarkChoice w → UnitaryTuple q → ℝ)
    (hF : ∀ x J, |F x J| ≤ 1) (x : UnitaryMarkChoice w) :
    |unitaryMarkDivided q I w A c X F x| ≤ 1 := by
  refine average_bound_aux q I _ _ _ fun J ↦ ?_
  unfold unitaryMarkTest
  split
  · exact hF _ _
  · simp

include hs in
/-- A uniform ratio bound controls every bounded test of the prime list and tuple. -/
theorem unitary_mark_fixed_error (hw : ∀ a, (w.window a).Nonempty)
    (F : UnitaryMarkChoice w → UnitaryTuple q → ℝ) (hF : ∀ x J, |F x J| ≤ 1)
    {ε : ℝ} (hr : ∀ x, |unitaryMarkRatio q I w A c X x - 1| ≤ ε) :
    |unitaryMarkedMeasure q I w (unitaryDivClass q A c) (unitaryDivScale q A X) F -
      unitaryMarkLaw q I w A c X F| ≤ ε := by
  rw [unitary_mark_fixed_exact q I w A c X hs, unitaryMarkLaw, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x : UnitaryMarkChoice w, unitaryMarkProbability w x * ε := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [← mul_sub, ← sub_one_mul, abs_mul,
        abs_of_nonneg (unitary_mark_probability_nonneg w x), abs_mul]
      apply mul_le_mul_of_nonneg_left _ (unitary_mark_probability_nonneg w x)
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (unitary_mark_divided_bound q I w A c X F hF x)).trans (hr x)
    _ = ε := by rw [← Finset.sum_mul, unitary_mark_probability_sum w hw, one_mul]

/-- The cost of replacing the marked density by the uniform tuple measure. -/
theorem unitary_mark_forget_error (F : UnitaryTuple q → ℝ) (hF : ∀ J, |F J| ≤ 1) :
    |unitaryMarkedMeasure q I w c X (fun _ ↦ F) - unitaryMarkAverage q I c X F| ≤
      unitaryMarkL1 q I w c X := by
  have hn : 0 ≤ unitaryPopulation q I (unitaryFree q) c X := Nat.cast_nonneg _
  rw [unitary_marked_forget, unitaryMarkL1, unitaryMarkAverage, unitaryMarkAverage,
    ← sub_div, abs_div, abs_of_nonneg hn, ← Finset.sum_sub_distrib]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun J _ ↦ ?_
  rw [← sub_one_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hF J)

include hs in
/-- The unmarked formula costs the ratio error plus the density error on
the box after prior divisions. -/
theorem unitary_mark_fixed_unmarked (hw : ∀ a, (w.window a).Nonempty)
    (F : UnitaryTuple q → ℝ) (hF : ∀ J, |F J| ≤ 1)
    {ε : ℝ} (hr : ∀ x, |unitaryMarkRatio q I w A c X x - 1| ≤ ε) :
    |unitaryMarkAverage q I (unitaryDivClass q A c) (unitaryDivScale q A X) F -
      unitaryMarkLaw q I w A c X (fun _ ↦ F)| ≤
      unitaryMarkL1 q I w (unitaryDivClass q A c) (unitaryDivScale q A X) + ε := by
  refine (abs_sub_le _ (unitaryMarkedMeasure q I w (unitaryDivClass q A c)
    (unitaryDivScale q A X) (fun _ ↦ F)) _).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm]
    exact unitary_mark_forget_error q I w _ _ F hF
  · exact unitary_mark_fixed_error q I w A c X hs hw _ (fun _ ↦ hF) hr

variable {a b : ι → ℝ}
    (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i))
    (hp : ∀ i, 2 ≤ Module.finrank ℚ (K i) → 0 < fullZetaResidue (K i))
    (hi : ∀ i, UnitaryInterval (I i) (a i) (b i))

include h hp hi hs in
/-- The scale threshold works for every class, earlier divisor and further
divisor. The filter is pulled back from the final divided scales. -/
theorem unitary_mark_ratio_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ι → ℝ, ∀ (A D : UnitaryTuple q) (c : UnitaryLabels q) (X : ι → ℝ),
      T ≤ unitaryDivScale q D (unitaryDivScale q A X) →
      |unitaryRatio q I D (unitaryDivClass q A c) (unitaryDivClass q D (unitaryDivClass q A c))
        (unitaryDivScale q A X) - 1| ≤ ε := by
  let β := UnitaryTuple q × UnitaryTuple q × UnitaryLabels q × (ι → ℝ)
  let Y := fun z : β ↦ unitaryDivScale q z.2.1 (unitaryDivScale q z.1 z.2.2.2)
  have ht := unitary_ratio_prior q I h hp hi hs (fun z : β ↦ z.1) (fun z ↦ z.2.1)
    (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2) (tendsto_comap (f := Y))
  obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_comap.mp
    (Metric.tendsto_nhds.mp ht ε hε))
  refine ⟨T, fun A D c X hx ↦ ?_⟩
  have he := hT _ hx (A, D, c, X) rfl
  rw [Real.dist_eq] at he
  exact he.le

include h hp hi hs in
/-- One threshold for the marked formula and the unmarked formula with
the explicit density error, for any fixed finite family of windows. -/
theorem unitary_mark_fixed_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ι → ℝ, ∀ (w : UnitaryMarkWindows K S α) (A : UnitaryTuple q)
      (c : UnitaryLabels q) (X : ι → ℝ), (∀ a, (w.window a).Nonempty) →
      (∀ x : UnitaryMarkChoice w, T ≤ unitaryDivScale q (unitaryMarkDivisor q w x)
        (unitaryDivScale q A X)) →
      (∀ F : UnitaryMarkChoice w → UnitaryTuple q → ℝ, (∀ x J, |F x J| ≤ 1) →
        |unitaryMarkedMeasure q I w (unitaryDivClass q A c) (unitaryDivScale q A X) F -
          unitaryMarkLaw q I w A c X F| ≤ ε) ∧
      (∀ F : UnitaryTuple q → ℝ, (∀ J, |F J| ≤ 1) →
        |unitaryMarkAverage q I (unitaryDivClass q A c) (unitaryDivScale q A X) F -
          unitaryMarkLaw q I w A c X (fun _ ↦ F)| ≤
          unitaryMarkL1 q I w (unitaryDivClass q A c) (unitaryDivScale q A X) + ε) := by
  obtain ⟨T, hT⟩ := unitary_mark_ratio_uniform q I hs h hp hi hε
  refine ⟨T, fun w A c X hw hx ↦ ?_⟩
  have hr : ∀ x, |unitaryMarkRatio q I w A c X x - 1| ≤ ε :=
    fun x ↦ hT A _ c X (hx x)
  exact ⟨fun F hF ↦ unitary_mark_fixed_error q I w A c X hs hw F hF hr,
    fun F hF ↦ unitary_mark_fixed_unmarked q I w A c X hs hw F hF hr⟩

include h hp hi hs in
/-- Fixed-window asymptotics, uniform over all tests. The remaining density
input is the mean absolute deviation in the box after prior divisions. -/
theorem unitary_mark_fixed_limit {β : Type} {l : Filter β}
    (W : β → UnitaryMarkWindows K S α) (B : β → UnitaryTuple q)
    (d : β → UnitaryLabels q) (Y : β → ι → ℝ)
    (hw : ∀ᶠ z in l, ∀ a, ((W z).window a).Nonempty)
    (hx : ∀ T : ι → ℝ, ∀ᶠ z in l, ∀ x : UnitaryMarkChoice (W z),
      T ≤ unitaryDivScale q (unitaryMarkDivisor q (W z) x) (unitaryDivScale q (B z) (Y z)))
    (hl : Tendsto (fun z ↦ unitaryMarkL1 q I (W z) (unitaryDivClass q (B z) (d z))
      (unitaryDivScale q (B z) (Y z))) l (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ z in l, ∀ F : UnitaryTuple q → ℝ, (∀ J, |F J| ≤ 1) →
      |unitaryMarkAverage q I (unitaryDivClass q (B z) (d z)) (unitaryDivScale q (B z) (Y z)) F -
        unitaryMarkLaw q I (W z) (B z) (d z) (Y z) (fun _ ↦ F)| ≤ ε := by
  intro ε hε
  obtain ⟨T, hT⟩ := unitary_mark_fixed_uniform (α := α) q I hs h hp hi (half_pos hε)
  filter_upwards [hw, hx T, hl.eventually (gt_mem_nhds (half_pos hε))] with z hw' hx' hl'
  intro F hF
  exact ((hT _ _ _ _ hw' hx').2 F hF).trans
    ((add_le_add_right (le_of_lt hl') _).trans_eq (add_halves ε))

end Manin
