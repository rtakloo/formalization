import Manin.UnitaryMarkEnlarged

/-! §19, final paragraph of Lemma 19.2. The full marked measure retains
the unused hit ratios after removing the used primes. Their integral on
each enlarged box is bounded uniformly in the size of the unused list. -/

namespace Manin

open NumberField Filter MeasureTheory
open scoped Classical nonZeroDivisors

variable {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] {K : ι → Type}
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] {S : Finset ℕ}
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)
    (w : UnitaryMarkWindows K S α) (v : UnitaryMarkWindows K S β)
    (hd : ∀ a b, Disjoint (w.window a) (v.window b))
    (c : UnitaryLabels q) (X : ι → ℝ)

omit [Fintype α] [Fintype β] in
/-- A single list with disjoint used and unused windows. -/
noncomputable def unitaryMarkJoin : UnitaryMarkWindows K S (α ⊕ β) where
  label := Sum.elim w.label v.label
  window := Sum.elim w.window v.window
  eligible := by
    rintro (a | b)
    · exact w.eligible a
    · exact v.eligible b
  separate := by
    rintro (a | b) (a' | b') h
    · exact w.separate a a' (fun e ↦ h (congrArg Sum.inl e))
    · exact hd a b'
    · exact (hd a' b).symm
    · exact v.separate b b' (fun e ↦ h (congrArg Sum.inr e))
  place := by
    rintro (a | b)
    · exact w.place a
    · exact v.place b
  linear := by
    rintro (a | b)
    · exact w.linear a
    · exact v.linear b
  labeled := by
    rintro (a | b)
    · exact w.labeled a
    · exact v.labeled b

/-- Forget only the unused primes. Their hit ratios occur once each,
with the used primes still weighted by the inverse window masses. -/
theorem unitary_marked_partial (F : UnitaryMarkChoice w → UnitaryTuple q → ℝ) :
    unitaryMarkedMeasure q I (unitaryMarkJoin w v hd) c X (fun x J ↦ F (fun a ↦ x (.inl a)) J) =
      unitaryMarkedMeasure q I w c X (fun x J ↦ unitaryMarkDensity v q J * F x J) := by
  let u := unitaryMarkJoin w v hd
  let e : UnitaryMarkChoice u ≃ UnitaryMarkChoice w × UnitaryMarkChoice v :=
    Equiv.sumPiEquivProdPi fun i ↦ ↥(u.window i)
  have he (J : UnitaryTuple q) (x : UnitaryMarkChoice u) :
      x ∈ unitaryMarkChoices q u J ↔
        (e x).1 ∈ unitaryMarkChoices q w J ∧ (e x).2 ∈ unitaryMarkChoices q v J := by
    simp only [unitary_mem_mark_choices, Sum.forall]
    rfl
  have hw : unitaryMarkWeight u = unitaryMarkWeight w * unitaryMarkWeight v :=
    Fintype.prod_sum_type _
  unfold unitaryMarkedMeasure
  congr 1
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  change (∑ x ∈ unitaryMarkChoices q u J, unitaryMarkWeight u * F (e x).1 J) = _
  calc
    _ = ∑ z ∈ unitaryMarkChoices q w J ×ˢ unitaryMarkChoices q v J,
        unitaryMarkWeight u * F z.1 J := by
      refine Finset.sum_bij (fun x _ ↦ e x) (fun x hx ↦
        Finset.mem_product.mpr ((he J x).mp hx)) (fun _ _ _ _ h ↦ e.injective h) ?_
        (fun _ _ ↦ rfl)
      intro z hz
      exact ⟨e.symm z, (he J _).mpr (by rw [e.apply_symm_apply]; exact Finset.mem_product.mp hz),
        e.apply_symm_apply z⟩
    _ = _ := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change (∑ _y ∈ unitaryMarkChoices q v J, unitaryMarkWeight u * F x J) =
        unitaryMarkWeight w * (unitaryMarkDensity v q J * F x J)
      rw [Finset.sum_const, nsmul_eq_mul, hw, unitaryMarkDensity, unitary_mark_choices_card,
        Nat.cast_prod, Finset.prod_div_distrib, div_eq_mul_inv, ← Finset.prod_inv_distrib,
        ← unitaryMarkWeight]
      ring

variable (hs : ∀ i, UnitaryRaySupport (q i) S)

include hd hs in
omit [Fintype β] in
/-- Disjointness prevents the inserted divisors from creating any unused hit. -/
theorem unitary_unused_hits (x : UnitaryMarkChoice w) (M : UnitaryTuple q)
    (b : β) (p : ↥(v.window b)) :
    unitaryHits q (v.place b p) (unitaryTimes q (unitaryMarkDivisor q w x) M) ↔
      unitaryHits q (v.place b p) M := by
  let r := v.place b p
  let D := unitaryMarkDivisor q w x
  have hn : ¬ r.2.asIdeal ∣ (D r.1).val := by
    intro h
    have hp := (v.eligible b _ p.property).1
    have hl := Finset.mem_filter.mp (v.linear b p)
    have ht : p.val ∣ unitaryTupleNorm q D := by
      rw [← hl.2]
      exact (map_dvd Ideal.absNorm h).trans (Finset.dvd_prod_of_mem
        (fun i ↦ Ideal.absNorm (D i).val) (Finset.mem_univ r.1))
    rw [show D = unitaryMarkDivisor q w x from rfl, unitary_mark_divisor_norm q w hs,
      hp.prime.dvd_finset_prod_iff] at ht
    obtain ⟨t, ht, htp⟩ := ht
    obtain ⟨a, ha⟩ := (unitary_mem_mark_primes w x).mp ht
    have hpt := (Nat.prime_dvd_prime_iff_eq hp (unitary_mark_eligible w x t ht).1).mp htp
    exact Finset.disjoint_left.mp (hd a b) (ha.trans hpt.symm ▸ (x a).property) p.property
  change r.2.asIdeal ∣ (D r.1).val * (M r.1).val ↔ r.2.asIdeal ∣ (M r.1).val
  rw [r.2.prime.dvd_mul, or_iff_right hn]

include hd hs in
theorem unitary_unused_density (x : UnitaryMarkChoice w) (M : UnitaryTuple q) :
    unitaryMarkDensity v q (unitaryTimes q (unitaryMarkDivisor q w x) M) =
      unitaryMarkDensity v q M := by
  simp only [unitaryMarkDensity, unitaryMarkN, unitary_unused_hits q w v hd hs x M]

include hd hs in
/-- Exact divided boxes retain the squarefree condition and every collision
with a used prime. The unused marks are summed over the residual tuple. -/
theorem unitary_marked_partial_reinsert (F : UnitaryMarkChoice w → UnitaryTuple q → ℝ) :
    unitaryMarkedMeasure q I (unitaryMarkJoin w v hd) c X
      (fun x ↦ unitaryHitTest q w (fun a ↦ x (.inl a)) (F (fun a ↦ x (.inl a)))) =
      (∑ x : UnitaryMarkChoice w, unitaryMarkWeight w *
        ∑ M ∈ (unitaryBoxes q I (unitaryDivClass q (unitaryMarkDivisor q w x) c)
          (unitaryDivScale q (unitaryMarkDivisor q w x) X)).filter
            (unitaryResidual q (unitaryMarkPrimes w x)), unitaryMarkDensity v q M * F x M) /
        unitaryPopulation q I (unitaryFree q) c X := by
  rw [unitary_marked_partial q I w v hd c X (fun x ↦ unitaryHitTest q w x (F x))]
  unfold unitaryMarkedMeasure
  congr 1
  have he (J : UnitaryTuple q) : unitaryMarkChoices q w J =
      Finset.univ.filter (fun x ↦ x ∈ unitaryMarkChoices q w J) := by simp
  simp_rw [Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext J
    rw [he J, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_filter, unitary_mark_reinsert q I w c X hs x]
  simp only [unitary_unused_density q w v hd hs x, unitary_hit_test_times, Finset.mul_sum]

theorem unitary_unused_density_nonneg (M : UnitaryTuple q) :
    0 ≤ unitaryMarkDensity v q M :=
  Finset.prod_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Expansion on any finite box, before imposing or dropping any restrictions. -/
theorem unitary_unused_expansion (B : Finset (UnitaryTuple q)) :
    (∑ M ∈ B, unitaryMarkDensity v q M) =
      unitaryMarkWeight v * ∑ y : UnitaryMarkChoice v,
        ((B.filter fun M ↦ ∀ p, unitaryHits q (unitaryMarkPlaces v y p) M).card : ℝ) := by
  have he (M : UnitaryTuple q) :
      unitaryMarkDensity v q M = unitaryMarkWeight v * (unitaryMarkChoices q v M).card := by
    rw [unitaryMarkDensity, unitary_mark_choices_card, Nat.cast_prod, Finset.prod_div_distrib,
      unitaryMarkWeight, Finset.prod_inv_distrib, div_eq_mul_inv, mul_comm]
  simp_rw [he, ← Finset.mul_sum]
  congr 1
  simp_rw [unitary_mark_hits, ← unitary_mem_mark_choices]
  have hc (s : Finset (UnitaryTuple q)) : (s.card : ℝ) = ∑ _M ∈ s, (1 : ℝ) := by simp
  simp_rw [hc, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

variable (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i))

include hs h in
/-- Unrestricted counts after unused divisions cost one normalized reciprocal
sum per window, uniformly even when the remaining scales are small. -/
theorem unitary_unused_box_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {α β : Type} [Fintype α] [Fintype β]
      (w : UnitaryMarkWindows K S α) (v : UnitaryMarkWindows K S β)
      (z : α → ℝ) (X : ι → ℝ), (∀ a, 0 < z a) → (∀ i, 0 < X i) →
      (∀ b, (v.window b).Nonempty) →
      (∑ M ∈ unitaryEnlarged q w.label z X, unitaryMarkDensity v q M) ≤
        C * (unitaryVolume X / ∏ a, z a) := by
  obtain ⟨C, hc, hb⟩ := unitary_enlarged_unused q h
  refine ⟨C, hc, ?_⟩
  intro α β _ _ w v z X hz hX hv
  let B := C * (unitaryVolume X / ∏ a, z a)
  have hw : 0 ≤ unitaryMarkWeight v :=
    Finset.prod_nonneg fun b _ ↦ inv_nonneg.mpr (unitary_mark_m_pos v b (hv b)).le
  rw [unitary_unused_expansion q v]
  calc
    _ ≤ unitaryMarkWeight v * ∑ y : UnitaryMarkChoice v,
        B * ∏ p ∈ unitaryMarkPrimes v y, (p : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦
        hb w.label z X hz hX hs (unitary_mark_eligible v y) _ (unitary_mark_linear v y)) hw
    _ = B := by
      rw [← Finset.mul_sum, mul_left_comm, unitary_mark_first_reciprocal v hv, mul_one]

/-- The outer measure with all unused densities at the residual tuple. -/
noncomputable def unitaryUnusedMeasure (G : (α → ℝ) → UnitaryTuple q → ℝ) : ℝ :=
  unitaryEnlargedMeasure q w X fun z M ↦ unitaryMarkDensity v q M * G z M

theorem unitary_unused_measure_nonneg (hX : ∀ i, 0 < X i)
    (G : (α → ℝ) → UnitaryTuple q → ℝ) (hG : ∀ z M, 0 ≤ G z M) :
    0 ≤ unitaryUnusedMeasure q w v X G :=
  unitary_enlarged_measure_nonneg q w X hX _ fun z M ↦
    mul_nonneg (unitary_unused_density_nonneg q v M) (hG z M)

/-- Conditional prime average with the collision-zero convention. -/
noncomputable def unitaryUnusedAverage (F : UnitaryMarkChoice w → UnitaryTuple q → ℝ) : ℝ :=
  unitaryEnlargedAverage q w X (unitaryEnlargedTest q w
    (fun x M ↦ unitaryMarkDensity v q M * F x M))

include hs h in
/-- The mass bound is independent of both lists and of the test. -/
theorem unitary_unused_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ {α β : Type} [Fintype α] [Fintype β]
      (w : UnitaryMarkWindows K S α) (v : UnitaryMarkWindows K S β)
      (X : ι → ℝ), (∀ i, 0 < X i) → (∀ a, (w.window a).Nonempty) →
      (∀ b, (v.window b).Nonempty) → unitaryUnusedMeasure q w v X (fun _ _ ↦ 1) ≤ C := by
  obtain ⟨C, hc, hb⟩ := unitary_unused_box_bound q hs h
  refine ⟨C, hc, ?_⟩
  intro α β _ _ w v X hX hw hv
  rw [unitaryUnusedMeasure, unitaryEnlargedMeasure]
  conv_rhs => rw [← mul_one C, ← unitary_block_share_sum w hw, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz ↦ ?_
  have hz' (a : α) := (unitary_block_pos w hz a).1
  have hp : 0 < ∏ a, z a := Finset.prod_pos fun a _ ↦ hz' a
  have hV := unitary_volume_pos hX
  have hshare : 0 ≤ unitaryBlockShare w z :=
    Finset.prod_nonneg fun a _ ↦ div_nonneg (unitary_block_pos w hz a).2.le
      (unitary_mark_m_pos w a (hw a)).le
  simp only [mul_one, ← Finset.mul_sum, unitaryEnlargedWeight]
  calc
    _ ≤ ((∏ a, z a) * unitaryBlockShare w z / unitaryVolume X) *
        (C * (unitaryVolume X / ∏ a, z a)) :=
      mul_le_mul_of_nonneg_left (hb w v z X hz' hX hv) (by positivity)
    _ = C * unitaryBlockShare w z := by field_simp; ring

private theorem unused_endpoint_bound (x : UnitaryMarkChoice w) :
    unitaryMarkWeight w ≤ 2 ^ Fintype.card α *
      (unitaryMarkProbability w x * ∏ a, unitaryMarkBlock w x a) := by
  rw [unitary_mark_probability, unitaryMarkPrimes,
    Finset.prod_image (unitary_mark_injective w x).injOn, mul_assoc,
    mul_left_comm (2 ^ Fintype.card α),
    ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hw : 0 ≤ unitaryMarkWeight w :=
    Finset.prod_nonneg fun a _ ↦ inv_nonneg.mpr
      (unitary_mark_m_pos w a ⟨_, (x a).property⟩).le
  apply le_mul_of_one_le_right hw
  rw [← Finset.prod_const_one (s := Finset.univ (α := α))]
  refine Finset.prod_le_prod (fun _ _ ↦ zero_le_one) fun a _ ↦ ?_
  have hp := (w.eligible a _ (x a).property).1
  rw [mul_comm (((x a).val : ℝ)⁻¹), ← mul_assoc, ← div_eq_mul_inv]
  exact (one_le_div (Nat.cast_pos.mpr hp.pos)).mpr (unitary_mark_endpoint_bounds hp).2.2.le

variable {a b : ι → ℝ}
    (hp : ∀ i, 2 ≤ Module.finrank ℚ (K i) → 0 < fullZetaResidue (K i))
    (hi : ∀ i, UnitaryInterval (I i) (a i) (b i))

include hs h hp hi in
/-- The second bound for the full marked measure, without a half-hit event.
Only the number of used marks is bounded. -/
theorem unitary_unused_domination (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X in atTop, ∀ (c : UnitaryLabels q)
      (α β : Type) [Fintype α] [Fintype β] (w : UnitaryMarkWindows K S α)
      (v : UnitaryMarkWindows K S β) (hd : ∀ a b, Disjoint (w.window a) (v.window b)),
      Fintype.card α ≤ k →
      ∀ F : UnitaryMarkChoice w → UnitaryTuple q → ℝ, (∀ x M, 0 ≤ F x M) →
        unitaryMarkedMeasure q I (unitaryMarkJoin w v hd) c X
          (fun x ↦ unitaryHitTest q w (fun a ↦ x (.inl a)) (F (fun a ↦ x (.inl a)))) ≤
          C * unitaryUnusedAverage q w v X F := by
  let r := unitaryScalar q a b S / 2
  have hr : 0 < r := half_pos (unitary_scalar_pos q I hp hi S)
  refine ⟨2 ^ k / r, by positivity, ?_⟩
  filter_upwards [unitary_scalar_lower q I h hp hi hs,
    eventually_ge_atTop (fun _ : ι ↦ (1 : ℝ))] with X hl hX
  intro c α β _ _ w v hd hk F hF
  have hx (i : ι) := zero_lt_one.trans_le (hX i)
  have hV := unitary_volume_pos hx
  have hn : r * unitaryVolume X < unitaryPopulation q I (unitaryFree q) c X := hl c
  let G := fun x M ↦ unitaryMarkDensity v q M * F x M
  have hg (x : UnitaryMarkChoice w) (M : UnitaryTuple q) : 0 ≤ G x M :=
    mul_nonneg (unitary_unused_density_nonneg q v M) (hF x M)
  rw [unitary_marked_partial_reinsert q I w v hd c X hs, unitaryUnusedAverage,
    unitary_enlarged_average_eq, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  let B := ∑ M ∈ unitaryEnlarged q w.label (unitaryMarkBlock w x) X, unitaryEnlargedTest q w G x M
  have hb : 0 ≤ B := by
    refine Finset.sum_nonneg fun M _ ↦ ?_
    unfold unitaryEnlargedTest
    split
    · exact hg x M
    · exact le_rfl
  have hw : 0 ≤ unitaryMarkWeight w :=
    Finset.prod_nonneg fun a _ ↦ inv_nonneg.mpr
      (unitary_mark_m_pos w a ⟨_, (x a).property⟩).le
  have hz : 0 < ∏ a, unitaryMarkBlock w x a :=
    Finset.prod_pos fun a _ ↦ (unitary_block_pos w (unitary_mark_block_mem w x) a).1
  have he := unitary_enlarged_test_bound q I w c X hs hx G hg x
  simp only [unitaryMarkTest, unitary_hit_test_times, ← Finset.sum_filter, Finset.filter_filter] at he
  let T := unitaryBoxes q I (unitaryDivClass q (unitaryMarkDivisor q w x) c)
    (unitaryDivScale q (unitaryMarkDivisor q w x) X)
  have ht : T.filter (unitaryResidual q (unitaryMarkPrimes w x)) =
      T.filter (fun M ↦ unitaryFree q M ∧ ∀ p ∈ unitaryMarkPrimes w x, ¬ p ∣ unitaryTupleNorm q M) :=
    by ext M; simp only [Finset.mem_filter, unitaryResidual]
  rw [← ht] at he
  calc
    _ ≤ unitaryMarkWeight w * B / (r * unitaryVolume X) :=
      div_le_div₀ (mul_nonneg hw hb) (mul_le_mul_of_nonneg_left he hw) (mul_pos hr hV) hn.le
    _ ≤ 2 ^ k * (unitaryMarkProbability w x * ∏ a, unitaryMarkBlock w x a) *
        B / (r * unitaryVolume X) := by
      apply div_le_div_of_nonneg_right _ (mul_pos hr hV).le
      apply mul_le_mul_of_nonneg_right _ hb
      exact (unused_endpoint_bound w x).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hk)
        (mul_nonneg (unitary_mark_probability_nonneg w x) hz.le))
    _ = _ := by dsimp only [B, G]; ring

section Local

variable {κ : Type} [Fintype κ] {Ω : κ → Type} [∀ j, MeasurableSpace (Ω j)]
    (μ : UnitaryTuple q → ∀ j, Measure (Ω j)) [∀ M j, IsProbabilityMeasure (μ M j)]

/-- The unused ratios multiply the outer tuple mass and the product of
local probabilities is taken at the residual tuple. -/
noncomputable def unitaryUnusedLocal (G : (α → ℝ) → UnitaryTuple q → (∀ j, Ω j) → ℝ) : ℝ :=
  unitaryUnusedMeasure q w v X fun z M ↦ ∫ y, G z M y ∂Measure.pi (μ M)

theorem unitary_unused_local_one :
    unitaryUnusedLocal q w v X μ (fun _ _ _ ↦ 1) =
      unitaryUnusedMeasure q w v X (fun _ _ ↦ 1) := by
  simp [unitaryUnusedLocal, integral_const]

include hs h in
theorem unitary_unused_local_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ {α β : Type} [Fintype α] [Fintype β]
      (w : UnitaryMarkWindows K S α) (v : UnitaryMarkWindows K S β)
      (X : ι → ℝ), (∀ i, 0 < X i) → (∀ a, (w.window a).Nonempty) →
      (∀ b, (v.window b).Nonempty) →
      ∀ (μ : UnitaryTuple q → ∀ j, Measure (Ω j)) [∀ M j, IsProbabilityMeasure (μ M j)],
        unitaryUnusedLocal q w v X μ (fun _ _ _ ↦ 1) ≤ C := by
  obtain ⟨C, hc, hb⟩ := unitary_unused_mass q hs h
  refine ⟨C, hc, ?_⟩
  intro α β _ _ w v X hX hw hv μ _
  rw [unitary_unused_local_one]
  exact hb w v X hX hw hv

/-- The inner sum uses only the used dyadic block probabilities. -/
noncomputable def unitaryUnusedLocalAverage
    (F : UnitaryMarkChoice w → UnitaryTuple q → (∀ j, Ω j) → ℝ) : ℝ :=
  unitaryUnusedLocal q w v X μ fun z M y ↦
    ∑ x ∈ unitaryBlockChoices w z, unitaryBlockProbability w z x *
      unitaryEnlargedTest q w (fun x M ↦ F x M y) x M

omit [∀ M j, IsProbabilityMeasure (μ M j)] in
theorem unitary_unused_local_average_eq
    (F : UnitaryMarkChoice w → UnitaryTuple q → (∀ j, Ω j) → ℝ)
    (hf : ∀ x M, Integrable (F x M) (Measure.pi (μ M))) :
    unitaryUnusedLocalAverage q w v X μ F =
      unitaryUnusedAverage q w v X (fun x M ↦ ∫ y, F x M y ∂Measure.pi (μ M)) := by
  let G := fun x M y ↦ unitaryMarkDensity v q M * F x M y
  have hg (x : UnitaryMarkChoice w) (M : UnitaryTuple q) :
      Integrable (G x M) (Measure.pi (μ M)) := (hf x M).const_mul _
  have he : unitaryUnusedLocalAverage q w v X μ F = unitaryEnlargedLocalAverage q w X μ G := by
    unfold unitaryUnusedLocalAverage unitaryUnusedLocal unitaryUnusedMeasure
      unitaryEnlargedLocalAverage unitaryEnlargedLocal
    congr 1
    funext z M
    rw [← integral_const_mul]
    congr 1
    funext y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    unfold unitaryEnlargedTest
    split
    · dsimp only [G]
      ring
    · simp
  rw [he, unitary_enlarged_local_average_eq q w X μ G hg]
  simp only [unitaryUnusedAverage, G, integral_const_mul]

include hs h hp hi in
/-- The same domination holds with arbitrary supplied local probability
factors and nonnegative integrable tests. -/
theorem unitary_unused_local_domination (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X in atTop, ∀ (c : UnitaryLabels q)
      (α β : Type) [Fintype α] [Fintype β] (w : UnitaryMarkWindows K S α)
      (v : UnitaryMarkWindows K S β) (hd : ∀ a b, Disjoint (w.window a) (v.window b)),
      Fintype.card α ≤ k →
      ∀ (μ : UnitaryTuple q → ∀ j, Measure (Ω j)) [∀ M j, IsProbabilityMeasure (μ M j)]
        (F : UnitaryMarkChoice w → UnitaryTuple q → (∀ j, Ω j) → ℝ),
        (∀ x M, Integrable (F x M) (Measure.pi (μ M))) → (∀ x M y, 0 ≤ F x M y) →
        unitaryMarkedMeasure q I (unitaryMarkJoin w v hd) c X
          (fun x ↦ unitaryHitTest q w (fun a ↦ x (.inl a))
            (fun M ↦ ∫ y, F (fun a ↦ x (.inl a)) M y ∂Measure.pi (μ M))) ≤
          C * unitaryUnusedLocalAverage q w v X μ F := by
  obtain ⟨C, hc, hb⟩ := unitary_unused_domination q I hs h hp hi k
  refine ⟨C, hc, ?_⟩
  filter_upwards [hb] with X hX
  intro c α β _ _ w v hd hk μ _ F hf hF
  let G := fun x M ↦ ∫ y, F x M y ∂Measure.pi (μ M)
  have hg : ∀ x M, 0 ≤ G x M := fun x M ↦ integral_nonneg (hF x M)
  exact (hX c α β w v hd hk G hg).trans_eq
    (congrArg (C * ·) (unitary_unused_local_average_eq q w v X μ F hf).symm)

end Local

end Manin
