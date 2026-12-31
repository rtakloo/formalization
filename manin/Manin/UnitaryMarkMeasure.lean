import Manin.UnitaryMarkChoices
import Manin.UnitaryResidual

/-! Lemma 19.2. The finite marked measure on squarefree tuples. -/

namespace Manin

open NumberField
open scoped Classical nonZeroDivisors

variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ) {S : Finset ℕ} {α : Type} [Fintype α]
    (w : UnitaryMarkWindows K S α) (c : UnitaryLabels q) (X : ι → ℝ)

/-- Each choice of one hitting prime in every window carries this weight. -/
noncomputable def unitaryMarkWeight : ℝ := ∏ a, (unitaryMarkM w a)⁻¹

/-- Integrate a test of the marked primes and the original tuple against the marked measure. -/
noncomputable def unitaryMarkedMeasure (F : UnitaryMarkChoice w → UnitaryTuple q → ℝ) : ℝ :=
  (∑ J ∈ (unitaryBoxes q I c X).filter (unitaryFree q),
    ∑ x ∈ unitaryMarkChoices q w J, unitaryMarkWeight w * F x J) /
      unitaryPopulation q I (unitaryFree q) c X

theorem unitary_marked_nonneg (F : UnitaryMarkChoice w → UnitaryTuple q → ℝ)
    (hF : ∀ x J, 0 ≤ F x J) : 0 ≤ unitaryMarkedMeasure q I w c X F := by
  refine div_nonneg (Finset.sum_nonneg fun J _ ↦ Finset.sum_nonneg fun x _ ↦
    mul_nonneg ?_ (hF x J)) (Nat.cast_nonneg _)
  exact Finset.prod_nonneg fun a _ ↦
    inv_nonneg.mpr (unitary_mark_m_pos w a ⟨(x a).val, (x a).property⟩).le

/-- Forgetting all the marks multiplies the original mass by the product of the hit ratios. -/
theorem unitary_marked_forget (F : UnitaryTuple q → ℝ) :
    unitaryMarkedMeasure q I w c X (fun _ J ↦ F J) =
      (∑ J ∈ (unitaryBoxes q I c X).filter (unitaryFree q),
        (∏ a, (unitaryMarkN q w J a : ℝ) / unitaryMarkM w a) * F J) /
          unitaryPopulation q I (unitaryFree q) c X := by
  unfold unitaryMarkedMeasure
  congr 1
  apply Finset.sum_congr rfl
  intro J _
  rw [Finset.sum_const, nsmul_eq_mul, unitary_mark_choices_card, Nat.cast_prod,
    Finset.prod_div_distrib, unitaryMarkWeight, Finset.prod_inv_distrib, div_eq_mul_inv, mul_assoc]

theorem unitary_marked_empty [IsEmpty α] (F : UnitaryMarkChoice w → UnitaryTuple q → ℝ) :
    unitaryMarkedMeasure q I w c X F =
      (∑ J ∈ (unitaryBoxes q I c X).filter (unitaryFree q), F (fun a ↦ isEmptyElim a) J) /
        unitaryPopulation q I (unitaryFree q) c X := by
  let x : UnitaryMarkChoice w := fun a ↦ isEmptyElim a
  have hf : F = fun _ J ↦ F x J :=
    funext fun _ ↦ congrArg F (funext fun a ↦ isEmptyElim a)
  rw [hf, unitary_marked_forget]
  simp [x]

/-- Simultaneous divisor of the labeled tuple, with all places at a given label multiplied. -/
noncomputable def unitaryMarkDivisor (x : UnitaryMarkChoice w) : UnitaryTuple q :=
  unitaryPrescription q (unitaryMarkPlaces w x)

/-- Insert the chosen places, giving the test value zero at every residual collision. -/
noncomputable def unitaryMarkTest (x : UnitaryMarkChoice w) (F : UnitaryTuple q → ℝ)
    (M : UnitaryTuple q) : ℝ :=
  if ∀ p ∈ unitaryMarkPrimes w x, ¬ p ∣ unitaryTupleNorm q M then
    F (unitaryTimes q (unitaryMarkDivisor q w x) M)
  else 0

theorem unitary_mark_test_collision (x : UnitaryMarkChoice w) (F : UnitaryTuple q → ℝ)
    (M : UnitaryTuple q) {p : ℕ} (hp : p ∈ unitaryMarkPrimes w x)
    (hd : p ∣ unitaryTupleNorm q M) : unitaryMarkTest q w x F M = 0 :=
  if_neg fun h ↦ h p hp hd

variable (hs : ∀ i, UnitaryRaySupport (q i) S)

include hs in
theorem unitary_mark_divisor_norm (x : UnitaryMarkChoice w) :
    unitaryTupleNorm q (unitaryMarkDivisor q w x) = ∏ p ∈ unitaryMarkPrimes w x, p :=
  unitary_prescription_norm q hs (unitary_mark_eligible w x) _ (unitary_mark_linear w x)

include hs in
/-- A fixed choice divides the box exactly and retains the residual collision filter. -/
theorem unitary_mark_reinsert (x : UnitaryMarkChoice w) (F : UnitaryTuple q → ℝ) :
    (∑ J ∈ ((unitaryBoxes q I c X).filter (unitaryFree q)).filter
      (fun J ↦ x ∈ unitaryMarkChoices q w J), F J) =
    ∑ M ∈ (unitaryBoxes q I (unitaryDivClass q (unitaryMarkDivisor q w x) c)
      (unitaryDivScale q (unitaryMarkDivisor q w x) X)).filter
        (unitaryResidual q (unitaryMarkPrimes w x)),
      F (unitaryTimes q (unitaryMarkDivisor q w x) M) := by
  let D := unitaryMarkDivisor q w x
  have hd (J : UnitaryTuple q) :
      x ∈ unitaryMarkChoices q w J ↔ ∀ i, (D i).val ∣ (J i).val :=
    (unitary_mem_mark_choices q w J x).trans ((unitary_mark_hits q w x J).symm.trans
      (unitary_prescription_dvd q hs (unitary_mark_eligible w x) _
        (unitary_mark_linear w x) J).symm)
  have hm (M : UnitaryTuple q) : unitaryTimes q D M ∈ unitaryBoxes q I c X ↔
      M ∈ unitaryBoxes q I (unitaryDivClass q D c) (unitaryDivScale q D X) := by
    simp only [unitaryBoxes, Fintype.mem_piFinset, unitaryTimes, unitaryDivClass,
      unitaryDivScale, unitary_ray_multiply_mem]
  have hf (M : UnitaryTuple q) : unitaryFree q (unitaryTimes q D M) ↔
      unitaryResidual q (unitaryMarkPrimes w x) M :=
    unitary_prescription_free q hs (unitary_mark_eligible w x) _ (unitary_mark_linear w x) M
  symm
  refine Finset.sum_bij (fun M _ ↦ unitaryTimes q D M) ?_
    (fun _ _ _ _ h ↦ unitary_times_inj q D h) ?_ (fun _ _ ↦ rfl)
  · intro M h
    obtain ⟨hM, hr⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(hm M).mpr hM, (hf M).mpr hr⟩,
      (hd _).mpr ((unitary_times_exists q D _).mpr ⟨M, rfl⟩)⟩
  · intro J h
    simp only [Finset.mem_filter] at h
    obtain ⟨M, rfl⟩ := (unitary_times_exists q D J).mp ((hd _).mp h.2)
    exact ⟨M, Finset.mem_filter.mpr ⟨(hm M).mp h.1.1, (hf M).mp h.1.2⟩, rfl⟩

include hs in
/-- Sum first over the marked primes and then over squarefree tuples in the divided boxes. -/
theorem unitary_marked_reinsert (F : UnitaryMarkChoice w → UnitaryTuple q → ℝ) :
    unitaryMarkedMeasure q I w c X F =
      (∑ x : UnitaryMarkChoice w, unitaryMarkWeight w *
        ∑ M ∈ (unitaryBoxes q I (unitaryDivClass q (unitaryMarkDivisor q w x) c)
          (unitaryDivScale q (unitaryMarkDivisor q w x) X)).filter
            (unitaryFree q), unitaryMarkTest q w x (F x) M) /
        unitaryPopulation q I (unitaryFree q) c X := by
  unfold unitaryMarkedMeasure
  congr 1
  have h (J : UnitaryTuple q) : unitaryMarkChoices q w J =
      Finset.univ.filter (fun x ↦ x ∈ unitaryMarkChoices q w J) := by simp
  simp_rw [Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext J
    rw [h J, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_filter, unitary_mark_reinsert q I w c X hs x]
  simp only [unitaryMarkTest, mul_ite, mul_zero, ← Finset.sum_filter, Finset.filter_filter]
  apply Finset.sum_congr _ (fun _ _ ↦ rfl)
  ext M
  simp only [Finset.mem_filter, unitaryResidual]

end Manin
