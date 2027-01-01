import Manin.UnitaryMarkDomination
import Manin.UnitaryMesh
import Mathlib.MeasureTheory.Constructions.Pi

/-! §19, Lemma 19.2(2). The outer measure assigns a common mass to every
residual tuple in a given enlarged box. The inner prime law is normalized
on the actual nonempty dyadic blocks, before any collision test. -/

namespace Manin

open NumberField Filter MeasureTheory
open scoped Classical nonZeroDivisors

variable {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] {K : ι → Type}
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] {S : Finset ℕ}
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)
    (w : UnitaryMarkWindows K S α) (v : UnitaryMarkWindows K S β)
    (c : UnitaryLabels q) (X : ι → ℝ)

/-- The left endpoint of the unique dyadic block containing the prime. -/
noncomputable def unitaryMarkEndpoint (p : ℕ) : ℝ := 2 ^ Nat.log 2 p

theorem unitary_mark_endpoint_bounds {p : ℕ} (hp : p.Prime) :
    0 < unitaryMarkEndpoint p ∧ unitaryMarkEndpoint p ≤ (p : ℝ) ∧
      (p : ℝ) < 2 * unitaryMarkEndpoint p := by
  unfold unitaryMarkEndpoint
  refine ⟨by positivity, ?_, ?_⟩
  · exact_mod_cast Nat.pow_log_le_self 2 hp.ne_zero
  · rw [← pow_succ']
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) p

theorem unitary_mark_endpoint_eq {p n : ℕ} (hp : (2 : ℝ) ^ n ≤ (p : ℝ))
    (hu : (p : ℝ) < 2 * (2 : ℝ) ^ n) : unitaryMarkEndpoint p = (2 : ℝ) ^ n := by
  rw [← pow_succ'] at hu
  rw [unitaryMarkEndpoint, Nat.log_eq_of_pow_le_of_lt_pow
    (by exact_mod_cast hp : 2 ^ n ≤ p) (by exact_mod_cast hu : p < 2 ^ (n + 1))]

/-- The canonical endpoint coincides with the full block from the fixed grid. -/
theorem unitary_mark_mesh_endpoint {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {N : ℕ} {block : ι → ℕ} {g : UnitaryFixed E S N block} {L s : ℝ} {i : ι} {p : ℕ}
    (hp : p ∈ unitaryFixedSlot g L s i) : UnitaryMeshBlock g L s i (unitaryMarkEndpoint p) := by
  obtain ⟨Q, hQ, hP⟩ := unitary_mesh_block hp
  obtain ⟨n, rfl⟩ := hQ.1
  obtain ⟨_, _, hl, hu⟩ := unitary_mem_window.mp hP
  rw [unitary_mark_endpoint_eq hl hu]
  exact hQ

noncomputable def unitaryMarkBlock (x : UnitaryMarkChoice w) (a : α) : ℝ :=
  unitaryMarkEndpoint (x a).val

/-- Take only endpoints with at least one eligible prime in the window. -/
noncomputable def unitaryMarkBlocks : Finset (α → ℝ) :=
  Fintype.piFinset fun a ↦ (w.window a).image unitaryMarkEndpoint

noncomputable def unitaryBlockPrimes (a : α) (t : ℝ) : Finset ↥(w.window a) :=
  Finset.univ.filter fun p ↦ unitaryMarkEndpoint p.val = t

noncomputable def unitaryBlockMass (a : α) (t : ℝ) : ℝ :=
  ∑ p ∈ unitaryBlockPrimes w a t, (p.val : ℝ)⁻¹

omit [Fintype α] in
/-- The mass is the reciprocal sum on the full intersection with the
half-open dyadic interval, including the left endpoint. -/
theorem unitary_block_mass_eq (a : α) (n : ℕ) :
    unitaryBlockMass w a (2 ^ n) =
      unitaryMass ((w.window a).filter fun p ↦
        (2 : ℝ) ^ n ≤ (p : ℝ) ∧ (p : ℝ) < 2 * (2 : ℝ) ^ n) := by
  rw [unitaryBlockMass, unitaryBlockPrimes, Finset.sum_filter, unitaryMass, Finset.sum_filter,
    ← Finset.sum_coe_sort (w.window a) (fun p : ℕ ↦ if
      (2 : ℝ) ^ n ≤ (p : ℝ) ∧ (p : ℝ) < 2 * (2 : ℝ) ^ n then (p : ℝ)⁻¹ else 0)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have he : unitaryMarkEndpoint p.val = (2 : ℝ) ^ n ↔
      (2 : ℝ) ^ n ≤ (p.val : ℝ) ∧ (p.val : ℝ) < 2 * (2 : ℝ) ^ n := by
    constructor
    · intro h
      rw [← h]
      exact (unitary_mark_endpoint_bounds (w.eligible a _ p.property).1).2
    · exact fun h ↦ unitary_mark_endpoint_eq h.1 h.2
  simp only [he]

noncomputable def unitaryBlockChoices (z : α → ℝ) : Finset (UnitaryMarkChoice w) :=
  Fintype.piFinset fun a ↦ unitaryBlockPrimes w a (z a)

theorem unitary_mem_block_choices (z : α → ℝ) (x : UnitaryMarkChoice w) :
    x ∈ unitaryBlockChoices w z ↔ unitaryMarkBlock w x = z := by
  simp [unitaryBlockChoices, unitaryBlockPrimes, unitaryMarkBlock, funext_iff]

theorem unitary_mark_block_mem (x : UnitaryMarkChoice w) :
    unitaryMarkBlock w x ∈ unitaryMarkBlocks w :=
  Fintype.mem_piFinset.mpr fun a ↦ Finset.mem_image_of_mem _ (x a).property

theorem unitary_block_pos {z : α → ℝ} (hz : z ∈ unitaryMarkBlocks w) (a : α) :
    0 < z a ∧ 0 < unitaryBlockMass w a (z a) := by
  obtain ⟨p, hp, he⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp hz a)
  refine ⟨he ▸ (unitary_mark_endpoint_bounds (w.eligible a p hp).1).1, ?_⟩
  refine Finset.sum_pos (fun r _ ↦ inv_pos.mpr (Nat.cast_pos.mpr
    (w.eligible a _ r.property).1.pos)) ⟨⟨p, hp⟩, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩

/-- Independent conditional probabilities on the selected blocks. -/
noncomputable def unitaryBlockProbability (z : α → ℝ) (x : UnitaryMarkChoice w) : ℝ :=
  ∏ a, 1 / (((x a).val : ℝ) * unitaryBlockMass w a (z a))

/-- The individual prime weights agree with the full eligible contact law. -/
theorem unitary_block_contact (x : UnitaryMarkChoice w) (n : α → ℕ)
    (hx : unitaryMarkBlock w x = fun a ↦ (2 : ℝ) ^ n a) :
    unitaryBlockProbability w (unitaryMarkBlock w x) x =
      ∏ a, unitaryContactWeight ((w.window a).filter fun p ↦
        (2 : ℝ) ^ n a ≤ (p : ℝ) ∧ (p : ℝ) < 2 * (2 : ℝ) ^ n a) (x a).val := by
  rw [unitaryBlockProbability, hx]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have he := (unitary_mark_endpoint_bounds (w.eligible a _ (x a).property).1).2
  change unitaryMarkBlock w x a ≤ _ ∧ _ < 2 * unitaryMarkBlock w x a at he
  rw [hx] at he
  rw [unitary_block_mass_eq, unitaryContactWeight, if_pos
    (Finset.mem_filter.mpr ⟨(x a).property, he⟩), one_div, mul_inv, div_eq_mul_inv]

theorem unitary_block_probability_sum {z : α → ℝ} (hz : z ∈ unitaryMarkBlocks w) :
    ∑ x ∈ unitaryBlockChoices w z, unitaryBlockProbability w z x = 1 := by
  unfold unitaryBlockChoices unitaryBlockProbability
  rw [← Finset.prod_univ_sum _
    (fun a (p : ↥(w.window a)) ↦ 1 / ((p.val : ℝ) * unitaryBlockMass w a (z a)))]
  refine Finset.prod_eq_one fun a _ ↦ ?_
  simp_rw [one_div, mul_inv]
  rw [← Finset.sum_mul, ← unitaryBlockMass, mul_inv_cancel₀ (unitary_block_pos w hz a).2.ne']

/-- The full window probability assigned to this vector of blocks. -/
noncomputable def unitaryBlockShare (z : α → ℝ) : ℝ :=
  ∏ a, unitaryBlockMass w a (z a) / unitaryMarkM w a

theorem unitary_block_probability {z : α → ℝ} (hz : z ∈ unitaryMarkBlocks w)
    (x : UnitaryMarkChoice w) :
    unitaryBlockShare w z * unitaryBlockProbability w z x = unitaryMarkProbability w x := by
  rw [unitaryBlockShare, unitaryBlockProbability, unitaryMarkProbability,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hm := (unitary_block_pos w hz a).2
  have hp : 0 < ((x a).val : ℝ) := Nat.cast_pos.mpr (w.eligible a _ (x a).property).1.pos
  have hw := unitary_mark_m_pos w a ⟨_, (x a).property⟩
  field_simp
  ring

/-- Regroup full-window sums without changing the individual prime weights. -/
theorem unitary_block_sum (f : UnitaryMarkChoice w → ℝ) :
    (∑ z ∈ unitaryMarkBlocks w, ∑ x ∈ unitaryBlockChoices w z, f x) = ∑ x, f x := by
  have he (z : α → ℝ) : unitaryBlockChoices w z =
      Finset.univ.filter (fun x ↦ unitaryMarkBlock w x = z) := by
    ext x
    simp [unitary_mem_block_choices]
  simp_rw [he]
  exact Finset.sum_fiberwise_of_maps_to (fun x _ ↦ unitary_mark_block_mem w x) f

theorem unitary_block_share_sum (hw : ∀ a, (w.window a).Nonempty) :
    ∑ z ∈ unitaryMarkBlocks w, unitaryBlockShare w z = 1 := by
  rw [← unitary_mark_probability_sum w hw, ← unitary_block_sum w]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  simp_rw [← unitary_block_probability w hz]
  rw [← Finset.mul_sum, unitary_block_probability_sum w hz, mul_one]

/-- Mass of a single residual tuple at the given dyadic endpoints. -/
noncomputable def unitaryEnlargedWeight (z : α → ℝ) : ℝ :=
  (∏ a, z a) * unitaryBlockShare w z / unitaryVolume X

/-- Integrate a test under the outer measure on residual tuples and blocks. -/
noncomputable def unitaryEnlargedMeasure (G : (α → ℝ) → UnitaryTuple q → ℝ) : ℝ :=
  ∑ z ∈ unitaryMarkBlocks w, ∑ M ∈ unitaryEnlarged q w.label z X,
    unitaryEnlargedWeight w X z * G z M

/-- The conditional prime sum is taken inside the outer integral. -/
noncomputable def unitaryEnlargedAverage (F : UnitaryMarkChoice w → UnitaryTuple q → ℝ) : ℝ :=
  unitaryEnlargedMeasure q w X fun z M ↦
    ∑ x ∈ unitaryBlockChoices w z, unitaryBlockProbability w z x * F x M

theorem unitary_enlarged_average_eq (F : UnitaryMarkChoice w → UnitaryTuple q → ℝ) :
    unitaryEnlargedAverage q w X F =
      ∑ x : UnitaryMarkChoice w, unitaryMarkProbability w x *
        ((∏ a, unitaryMarkBlock w x a) / unitaryVolume X) *
          ∑ M ∈ unitaryEnlarged q w.label (unitaryMarkBlock w x) X, F x M := by
  rw [unitaryEnlargedAverage, unitaryEnlargedMeasure, ← unitary_block_sum w]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [(unitary_mem_block_choices w z x).mp hx]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [unitaryEnlargedWeight, ← unitary_block_probability w hz]
  ring

theorem unitary_enlarged_average_one :
    unitaryEnlargedAverage q w X (fun _ _ ↦ 1) =
      unitaryEnlargedMeasure q w X (fun _ _ ↦ 1) := by
  unfold unitaryEnlargedAverage unitaryEnlargedMeasure
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  simp_rw [mul_one, unitary_block_probability_sum w hz, mul_one]

theorem unitary_enlarged_measure_nonneg (hX : ∀ i, 0 < X i)
    (G : (α → ℝ) → UnitaryTuple q → ℝ) (hG : ∀ z M, 0 ≤ G z M) :
    0 ≤ unitaryEnlargedMeasure q w X G := by
  refine Finset.sum_nonneg fun z hz ↦ Finset.sum_nonneg fun M _ ↦
    mul_nonneg (div_nonneg (mul_nonneg ?_ ?_) (unitary_volume_pos hX).le) (hG z M)
  · exact Finset.prod_nonneg fun a _ ↦ (unitary_block_pos w hz a).1.le
  · refine Finset.prod_nonneg fun a _ ↦ div_nonneg (unitary_block_pos w hz a).2.le ?_
    obtain ⟨p, hp, _⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp hz a)
    exact (unitary_mark_m_pos w a ⟨p, hp⟩).le

/-- The mass bound uses unrestricted counts at all scales, and the sum of
the block shares is one. The constant is independent of the windows. -/
theorem unitary_enlarged_measure_bound
    (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type) [Fintype α] (w : UnitaryMarkWindows K S α)
      (X : ι → ℝ), (∀ i, 0 < X i) → (∀ a, (w.window a).Nonempty) →
      unitaryEnlargedMeasure q w X (fun _ _ ↦ 1) ≤ C := by
  obtain ⟨C, hc, hb⟩ := unitary_enlarged_card q h
  refine ⟨C, hc, ?_⟩
  intro α _ w X hX hw
  rw [unitaryEnlargedMeasure]
  conv_rhs => rw [← mul_one C, ← unitary_block_share_sum w hw, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz ↦ ?_
  have hz' (a : α) := (unitary_block_pos w hz a).1
  have hp : 0 < ∏ a, z a := Finset.prod_pos fun a _ ↦ hz' a
  have hv := unitary_volume_pos hX
  have hs : 0 ≤ unitaryBlockShare w z :=
    Finset.prod_nonneg fun a _ ↦ div_nonneg (unitary_block_pos w hz a).2.le
      (unitary_mark_m_pos w a (hw a)).le
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, unitaryEnlargedWeight]
  calc
    _ ≤ C * (unitaryVolume X / ∏ a, z a) *
        ((∏ a, z a) * unitaryBlockShare w z / unitaryVolume X) :=
      mul_le_mul_of_nonneg_right (hb w.label z X hz' hX) (by positivity)
    _ = C * unitaryBlockShare w z := by field_simp; ring

/-- Test zero on collisions, including tuples which are already nonsquarefree. -/
noncomputable def unitaryEnlargedTest (F : UnitaryMarkChoice w → UnitaryTuple q → ℝ)
    (x : UnitaryMarkChoice w) (M : UnitaryTuple q) : ℝ :=
  if unitaryResidual q (unitaryMarkPrimes w x) M then F x M else 0

theorem unitary_enlarged_test_collision (F : UnitaryMarkChoice w → UnitaryTuple q → ℝ)
    (x : UnitaryMarkChoice w) (M : UnitaryTuple q) {p : ℕ} (hp : p ∈ unitaryMarkPrimes w x)
    (hd : p ∣ unitaryTupleNorm q M) : unitaryEnlargedTest q w F x M = 0 :=
  if_neg fun h ↦ h.2 p hp hd

private theorem mark_weight_endpoint (x : UnitaryMarkChoice w) :
    unitaryMarkWeight w ≤ 2 ^ Fintype.card α *
      (unitaryMarkProbability w x * ∏ a, unitaryMarkBlock w x a) := by
  rw [unitaryMarkWeight, unitaryMarkProbability, ← Finset.card_univ, ← Finset.prod_const,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun a _ ↦ inv_nonneg.mpr
    (unitary_mark_m_pos w a ⟨_, (x a).property⟩).le) fun a _ ↦ ?_
  have hp := (w.eligible a _ (x a).property).1
  have hm := unitary_mark_m_pos w a ⟨_, (x a).property⟩
  have hn : 0 < ((x a).val : ℝ) := Nat.cast_pos.mpr hp.pos
  calc
    _ = 1 * (unitaryMarkM w a)⁻¹ := (one_mul _).symm
    _ ≤ (2 * unitaryMarkBlock w x a / (x a).val) * (unitaryMarkM w a)⁻¹ :=
      mul_le_mul_of_nonneg_right ((one_le_div hn).mpr
        (unitary_mark_endpoint_bounds hp).2.2.le) (inv_nonneg.mpr hm.le)
    _ = _ := by field_simp

variable (hs : ∀ i, UnitaryRaySupport (q i) S)

include hs in
/-- For a fixed prime list the exact divided box is contained in the
enlargement at the corresponding left endpoints. -/
theorem unitary_enlarged_test_bound (hX : ∀ i, 0 < X i)
    (F : UnitaryMarkChoice w → UnitaryTuple q → ℝ) (hF : ∀ x M, 0 ≤ F x M)
    (x : UnitaryMarkChoice w) :
    (∑ M ∈ (unitaryBoxes q I (unitaryDivClass q (unitaryMarkDivisor q w x) c)
      (unitaryDivScale q (unitaryMarkDivisor q w x) X)).filter (unitaryFree q),
      unitaryMarkTest q w x (unitaryHitTest q w x (F x)) M) ≤
      ∑ M ∈ unitaryEnlarged q w.label (unitaryMarkBlock w x) X, unitaryEnlargedTest q w F x M := by
  have hp (a : α) := unitary_mark_endpoint_bounds (w.eligible a _ (x a).property).1
  have hu : unitaryBoxes q I (unitaryDivClass q (unitaryMarkDivisor q w x) c)
      (unitaryDivScale q (unitaryMarkDivisor q w x) X) ⊆
      unitaryEnlarged q w.label (unitaryMarkBlock w x) X := by
    rw [unitaryMarkDivisor, unitary_mark_scale q hs w x X]
    exact unitary_enlarged_subset q I _ _ (fun a ↦ (hp a).1) (fun a ↦ (hp a).2.1) hX
  refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    ((Finset.filter_subset _ _).trans hu) ?_)
  · intro M hM
    have hf := (Finset.mem_filter.mp hM).2
    simp only [unitaryMarkTest, unitary_hit_test_times, unitaryEnlargedTest, unitaryResidual,
      hf, true_and, le_refl]
  · intro M _ _
    unfold unitaryEnlargedTest
    split
    · exact hF x M
    · exact le_rfl

variable {a b : ι → ℝ}
    (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i))
    (hp : ∀ i, 2 ≤ Module.finrank ℚ (K i) → 0 < fullZetaResidue (K i))
    (hi : ∀ i, UnitaryInterval (I i) (a i) (b i))

include h hp hi hs in
/-- Second domination in Lemma 19.2(2). The original scales must be large.
The argument applies even if some divided scales are small. -/
theorem unitary_hit_enlarged_domination (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X in atTop, ∀ (c : UnitaryLabels q)
      (α β : Type) [Fintype α] [Fintype β] (w : UnitaryMarkWindows K S α)
      (v : UnitaryMarkWindows K S β), Fintype.card α ≤ k →
      (∀ a, (w.window a).Nonempty) → (∀ b, (v.window b).Nonempty) →
      ∀ F : UnitaryMarkChoice w → UnitaryTuple q → ℝ, (∀ x M, 0 ≤ F x M) →
        unitaryHitAverage q I w v c X F ≤ C *
          unitaryEnlargedAverage q w X (unitaryEnlargedTest q w F) := by
  let r := unitaryScalar q a b S / 2
  have hr : 0 < r := half_pos (unitary_scalar_pos q I hp hi S)
  refine ⟨2 ^ k * (2 ^ k / r), by positivity, ?_⟩
  filter_upwards [unitary_scalar_lower q I h hp hi hs,
    eventually_ge_atTop (fun _ : ι ↦ (1 : ℝ))] with X hl hX
  intro c α β _ _ w v hk hw hv F hF
  have hx (i : ι) := zero_lt_one.trans_le (hX i)
  have hV := unitary_volume_pos hx
  have hn : r * unitaryVolume X < unitaryPopulation q I (unitaryFree q) c X := hl c
  refine (unitary_hit_marked_bound q I w v c X hw hv F hF).trans ?_
  rw [unitary_marked_reinsert q I w c X hs, unitary_enlarged_average_eq, Finset.sum_div,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  let B := ∑ M ∈ unitaryEnlarged q w.label (unitaryMarkBlock w x) X, unitaryEnlargedTest q w F x M
  have hb : 0 ≤ B := by
    refine Finset.sum_nonneg fun M _ ↦ ?_
    unfold unitaryEnlargedTest
    split
    · exact hF x M
    · exact le_rfl
  have hw' : 0 ≤ unitaryMarkWeight w :=
    Finset.prod_nonneg fun a _ ↦ inv_nonneg.mpr (unitary_mark_m_pos w a (hw a)).le
  have hm := unitary_mark_probability_nonneg w x
  have hz : 0 < ∏ a, unitaryMarkBlock w x a :=
    Finset.prod_pos fun a _ ↦ (unitary_block_pos w (unitary_mark_block_mem w x) a).1
  have hk' : (2 : ℝ) ^ Fintype.card α ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hd := unitary_enlarged_test_bound q I w c X hs hx F hF x
  calc
    _ ≤ 2 ^ k * (unitaryMarkWeight w * B / (r * unitaryVolume X)) :=
      mul_le_mul hk' (div_le_div₀ (mul_nonneg hw' hb) (mul_le_mul_of_nonneg_left hd hw')
        (mul_pos hr hV) hn.le) (div_nonneg (mul_nonneg hw' (Finset.sum_nonneg fun M _ ↦ by
          unfold unitaryMarkTest
          split
          · rw [unitary_hit_test_times]
            exact hF x M
          · exact le_rfl)) ((mul_pos hr hV).trans hn).le) (by positivity)
    _ ≤ 2 ^ k * (2 ^ k * (unitaryMarkProbability w x * ∏ a, unitaryMarkBlock w x a) *
        B / (r * unitaryVolume X)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ (mul_pos hr hV).le
      apply mul_le_mul_of_nonneg_right _ hb
      exact (mark_weight_endpoint w x).trans
        (mul_le_mul_of_nonneg_right hk' (mul_nonneg hm hz.le))
    _ = _ := by dsimp only [B]; ring

section Local

variable {κ : Type} [Fintype κ] {Ω : κ → Type} [∀ j, MeasurableSpace (Ω j)]
    (μ : UnitaryTuple q → ∀ j, Measure (Ω j)) [∀ M j, IsProbabilityMeasure (μ M j)]

/-- The supplied local factors may vary with the residual tuple. Their
product is a probability before the marked primes are inserted. -/
noncomputable def unitaryEnlargedLocal (G : (α → ℝ) → UnitaryTuple q → (∀ j, Ω j) → ℝ) : ℝ :=
  unitaryEnlargedMeasure q w X fun z M ↦ ∫ y, G z M y ∂Measure.pi (μ M)

theorem unitary_enlarged_local_one :
    unitaryEnlargedLocal q w X μ (fun _ _ _ ↦ 1) =
      unitaryEnlargedMeasure q w X (fun _ _ ↦ 1) := by
  simp [unitaryEnlargedLocal, integral_const]

/-- Integrate the conditional law of the primes against the outer
measure with its local factors. -/
noncomputable def unitaryEnlargedLocalAverage
    (F : UnitaryMarkChoice w → UnitaryTuple q → (∀ j, Ω j) → ℝ) : ℝ :=
  unitaryEnlargedLocal q w X μ fun z M y ↦
    ∑ x ∈ unitaryBlockChoices w z, unitaryBlockProbability w z x *
      unitaryEnlargedTest q w (fun x M ↦ F x M y) x M

omit [∀ M j, IsProbabilityMeasure (μ M j)] in
theorem unitary_enlarged_local_average_eq
    (F : UnitaryMarkChoice w → UnitaryTuple q → (∀ j, Ω j) → ℝ)
    (hf : ∀ x M, Integrable (F x M) (Measure.pi (μ M))) :
    unitaryEnlargedLocalAverage q w X μ F =
      unitaryEnlargedAverage q w X (unitaryEnlargedTest q w
        (fun x M ↦ ∫ y, F x M y ∂Measure.pi (μ M))) := by
  unfold unitaryEnlargedLocalAverage unitaryEnlargedLocal unitaryEnlargedAverage
  congr 1
  funext z M
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_const_mul]
    by_cases hr : unitaryResidual q (unitaryMarkPrimes w x) M
    · simp only [unitaryEnlargedTest, if_pos hr]
    · simp only [unitaryEnlargedTest, if_neg hr, integral_zero]
  · intro x _
    apply Integrable.const_mul
    by_cases hr : unitaryResidual q (unitaryMarkPrimes w x) M
    · simpa only [unitaryEnlargedTest, if_pos hr] using hf x M
    · simp only [unitaryEnlargedTest, if_neg hr]
      exact integrable_zero _ _ _

include h hp hi hs in
/-- Apply the second bound with the supplied product laws on both sides.
The geometric identification of these laws is a separate input. -/
theorem unitary_hit_enlarged_local (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X in atTop, ∀ (c : UnitaryLabels q)
      (α β : Type) [Fintype α] [Fintype β] (w : UnitaryMarkWindows K S α)
      (v : UnitaryMarkWindows K S β), Fintype.card α ≤ k →
      (∀ a, (w.window a).Nonempty) → (∀ b, (v.window b).Nonempty) →
      ∀ (μ : UnitaryTuple q → ∀ j, Measure (Ω j)) [∀ M j, IsProbabilityMeasure (μ M j)]
        (F : UnitaryMarkChoice w → UnitaryTuple q → (∀ j, Ω j) → ℝ),
        (∀ x M, Integrable (F x M) (Measure.pi (μ M))) → (∀ x M y, 0 ≤ F x M y) →
        unitaryHitAverage q I w v c X (fun x M ↦ ∫ y, F x M y ∂Measure.pi (μ M)) ≤
          C * unitaryEnlargedLocalAverage q w X μ F := by
  obtain ⟨C, hc, hb⟩ := unitary_hit_enlarged_domination q I hs h hp hi k
  refine ⟨C, hc, ?_⟩
  filter_upwards [hb] with X hX
  intro c α β _ _ w v hk hw hv μ _ F hf hF
  rw [unitary_enlarged_local_average_eq q w X μ F hf]
  exact hX c α β w v hk hw hv _ fun x M ↦ integral_nonneg (hF x M)

end Local

end Manin
