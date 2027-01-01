import Manin.UnitaryMarkMeasure
import Manin.UnitaryDivWeights

/-! Lemma 19.2. The first two moments of the density after forgetting the
marks. A diagonal pair in a window prescribes its prime only once. -/

namespace Manin

open NumberField Filter Topology
open scoped Classical nonZeroDivisors

variable {ι α : Type} [Fintype ι] [Fintype α] {K : ι → Type}
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] {S : Finset ℕ}
    (w : UnitaryMarkWindows K S α) (x y : UnitaryMarkChoice w)

/-- Each window contributes either one prime or two distinct primes. -/
noncomputable def unitaryMarkPairPrimes : Finset ℕ :=
  Finset.univ.biUnion fun a ↦ {(x a).val, (y a).val}

theorem unitary_mem_mark_pair_primes {p : ℕ} :
    p ∈ unitaryMarkPairPrimes w x y ↔ ∃ a, p = (x a).val ∨ p = (y a).val := by
  simp [unitaryMarkPairPrimes]

theorem unitary_mark_pair_eligible : ∀ p ∈ unitaryMarkPairPrimes w x y, p.Prime ∧ p ∉ S := by
  intro p hp
  obtain ⟨a, rfl | rfl⟩ := (unitary_mem_mark_pair_primes w x y).mp hp
  · exact w.eligible a _ (x a).property
  · exact w.eligible a _ (y a).property

private theorem pair_window (p : ↥(unitaryMarkPairPrimes w x y)) :
    ∃ a, p.val ∈ w.window a := by
  obtain ⟨a, ha⟩ := (unitary_mem_mark_pair_primes w x y).mp p.property
  refine ⟨a, ?_⟩
  rcases ha with h | h
  · rw [h]
    exact (x a).property
  · rw [h]
    exact (y a).property

noncomputable def unitaryMarkPairPlaces (p : ↥(unitaryMarkPairPrimes w x y)) : UnitaryPlace K :=
  w.place (Classical.choose (pair_window w x y p)) ⟨p.val, Classical.choose_spec
    (pair_window w x y p)⟩

theorem unitary_mark_pair_linear (p : ↥(unitaryMarkPairPrimes w x y)) :
    unitaryMarkPairPlaces w x y p ∈ unitaryLinearPlaces K p.val :=
  w.linear (Classical.choose (pair_window w x y p)) ⟨p.val, Classical.choose_spec
    (pair_window w x y p)⟩

omit [Fintype α] in
private theorem same_place {a b : α} (h : a = b) (p : ↥(w.window a)) (r : ↥(w.window b))
    (hp : p.val = r.val) : w.place a p = w.place b r := by
  subst b
  rw [Subtype.ext hp]

theorem unitary_mark_pair_place_at (a : α) (p : ↥(w.window a))
    (hp : p.val ∈ unitaryMarkPairPrimes w x y) :
    unitaryMarkPairPlaces w x y ⟨p.val,hp⟩ = w.place a p := by
  let r : ↥(unitaryMarkPairPrimes w x y) := ⟨p.val,hp⟩
  have he : Classical.choose (pair_window w x y r) = a := by
    by_contra h
    exact Finset.disjoint_left.mp (w.separate _ _ h)
      (Classical.choose_spec (pair_window w x y r)) p.property
  exact same_place w he _ _ rfl

variable (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)
    (c : UnitaryLabels q) (X : ι → ℝ)

theorem unitary_mark_pair_hits (J : UnitaryTuple q) :
    (∀ p, unitaryHits q (unitaryMarkPairPlaces w x y p) J) ↔
      x ∈ unitaryMarkChoices q w J ∧ y ∈ unitaryMarkChoices q w J := by
  rw [unitary_mem_mark_choices, unitary_mem_mark_choices]
  constructor
  · intro h
    constructor
    · intro a
      rw [← unitary_mark_pair_place_at w x y a (x a)
        ((unitary_mem_mark_pair_primes w x y).mpr ⟨a, Or.inl rfl⟩)]
      exact h _
    · intro a
      rw [← unitary_mark_pair_place_at w x y a (y a)
        ((unitary_mem_mark_pair_primes w x y).mpr ⟨a, Or.inr rfl⟩)]
      exact h _
  · rintro ⟨hx, hy⟩ p
    obtain ⟨a, ha⟩ := (unitary_mem_mark_pair_primes w x y).mp p.property
    rcases ha with h | h
    · have he : p = ⟨(x a).val, (unitary_mem_mark_pair_primes w x y).mpr
          ⟨a, Or.inl rfl⟩⟩ := Subtype.ext h
      rw [he, unitary_mark_pair_place_at]
      exact hx a
    · have he : p = ⟨(y a).val, (unitary_mem_mark_pair_primes w x y).mpr
          ⟨a, Or.inr rfl⟩⟩ := Subtype.ext h
      rw [he, unitary_mark_pair_place_at]
      exact hy a

/-- The density on tuples after the marked primes are forgotten. -/
noncomputable def unitaryMarkDensity (J : UnitaryTuple q) : ℝ :=
  ∏ a, (unitaryMarkN q w J a : ℝ) / unitaryMarkM w a

noncomputable def unitaryMarkMoment (k : ℕ) : ℝ :=
  (∑ J ∈ (unitaryBoxes q I c X).filter (unitaryFree q), unitaryMarkDensity w q J ^ k) /
    unitaryPopulation q I (unitaryFree q) c X

private theorem density_card (J : UnitaryTuple q) :
    unitaryMarkDensity w q J = (unitaryMarkChoices q w J).card * unitaryMarkWeight w := by
  rw [unitaryMarkDensity, unitary_mark_choices_card, Nat.cast_prod, Finset.prod_div_distrib,
    unitaryMarkWeight, Finset.prod_inv_distrib, div_eq_mul_inv]

private theorem event_sum (e : UnitaryTuple q → Prop) :
    (∑ J ∈ (unitaryBoxes q I c X).filter (unitaryFree q), if e J then (1 : ℝ) else 0) =
      unitaryPopulation q I (fun J ↦ e J ∧ unitaryFree q J) c X := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_filter]
  unfold unitaryPopulation
  congr 2
  ext J
  simp only [Finset.mem_filter, and_comm]

theorem unitary_mark_first_moment :
    unitaryMarkMoment w q I c X 1 =
      unitaryMarkWeight w * ∑ x : UnitaryMarkChoice w,
        unitaryWeight q I (fun J ↦ ∀ p, unitaryHits q (unitaryMarkPlaces w x p) J) c X := by
  unfold unitaryMarkMoment unitaryWeight
  rw [← Finset.sum_div, ← mul_div_assoc]
  congr 1
  simp_rw [pow_one, density_card, mul_comm _ (unitaryMarkWeight w), ← Finset.mul_sum]
  congr 1
  simp_rw [← event_sum q I c X, unitary_mark_hits, ← unitary_mem_mark_choices]
  rw [Finset.sum_comm]
  simp

theorem unitary_mark_second_moment :
    unitaryMarkMoment w q I c X 2 =
      unitaryMarkWeight w ^ 2 * ∑ x : UnitaryMarkChoice w, ∑ y : UnitaryMarkChoice w,
        unitaryWeight q I (fun J ↦ ∀ p, unitaryHits q (unitaryMarkPairPlaces w x y p) J) c X := by
  unfold unitaryMarkMoment unitaryWeight
  simp_rw [← Finset.sum_div]
  rw [← mul_div_assoc]
  congr 1
  simp_rw [density_card, mul_pow, mul_comm _ (unitaryMarkWeight w ^ 2), ← Finset.mul_sum]
  congr 1
  simp_rw [← event_sum q I c X, unitary_mark_pair_hits]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (UnitaryMarkChoice w)))
    (t := (unitaryBoxes q I c X).filter (unitaryFree q))]
  apply Finset.sum_congr rfl
  intro J _
  simp [ite_and, Finset.sum_ite, sq]

theorem unitary_mark_first_reciprocal (hw : ∀ a, (w.window a).Nonempty) :
    unitaryMarkWeight w * ∑ x : UnitaryMarkChoice w,
      ∏ p ∈ unitaryMarkPrimes w x, (p : ℝ)⁻¹ = 1 := by
  have he (x : UnitaryMarkChoice w) : (∏ p ∈ unitaryMarkPrimes w x, (p : ℝ)⁻¹) =
      ∏ a, ((x a).val : ℝ)⁻¹ :=
    Finset.prod_image (unitary_mark_injective w x).injOn
  simp_rw [he]
  rw [← Fintype.prod_sum (fun a (p : ↥(w.window a)) ↦ (p.val : ℝ)⁻¹),
    unitaryMarkWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun a _ ↦ ?_
  rw [Finset.sum_coe_sort _ (fun p : ℕ ↦ (p : ℝ)⁻¹)]
  exact inv_mul_cancel₀ (unitary_mark_m_pos w a (hw a)).ne'

theorem unitary_mark_pair_reciprocal :
    (∏ p ∈ unitaryMarkPairPrimes w x y, (p : ℝ)⁻¹) =
      ∏ a, ∏ p ∈ ({(x a).val, (y a).val} : Finset ℕ), (p : ℝ)⁻¹ := by
  apply Finset.prod_biUnion
  intro a _ b _ h
  apply (w.separate a b h).mono
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact (x a).property
    · rw [Finset.mem_singleton.mp hp]
      exact (y a).property
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact (x b).property
    · rw [Finset.mem_singleton.mp hp]
      exact (y b).property

/-- Summing over the second mark gives the diagonal term once and the
off-diagonal terms with two reciprocal factors. -/
theorem unitary_mark_pair_inner (W : Finset ℕ) (p : ↥W) :
    (∑ r : ↥W, ∏ t ∈ ({p.val, r.val} : Finset ℕ), (t : ℝ)⁻¹) =
      (p.val : ℝ)⁻¹ * (unitaryMass W + 1 - (p.val : ℝ)⁻¹) := by
  have he (r : ↥W) : (∏ t ∈ ({p.val, r.val} : Finset ℕ), (t : ℝ)⁻¹) =
      (p.val : ℝ)⁻¹ * ((r.val : ℝ)⁻¹ + if r = p then 1 - (p.val : ℝ)⁻¹ else 0) := by
    by_cases h : r = p
    · subst r
      simp
    · have hn : p.val ≠ r.val := fun e ↦ h (Subtype.ext e.symm)
      simp [h, hn, mul_comm]
  simp_rw [he]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
    Finset.sum_coe_sort _ (fun p : ℕ ↦ (p : ℝ)⁻¹), unitaryMass, add_sub_assoc]

theorem unitary_mark_second_reciprocal (hw : ∀ a, (w.window a).Nonempty) :
    unitaryMarkWeight w ^ 2 * ∑ x : UnitaryMarkChoice w, ∑ y : UnitaryMarkChoice w,
      ∏ p ∈ unitaryMarkPairPrimes w x y, (p : ℝ)⁻¹ ≤
        ∏ a, (1 + (unitaryMarkM w a)⁻¹) := by
  simp_rw [unitary_mark_pair_reciprocal]
  have he (x : UnitaryMarkChoice w) :
      (∑ y : UnitaryMarkChoice w, ∏ a, ∏ p ∈ ({(x a).val, (y a).val} : Finset ℕ),
        (p : ℝ)⁻¹) =
        ∏ a, ((x a).val : ℝ)⁻¹ * (unitaryMarkM w a + 1 - ((x a).val : ℝ)⁻¹) := by
    rw [← Fintype.prod_sum (fun a (r : ↥(w.window a)) ↦
      ∏ p ∈ ({(x a).val, r.val} : Finset ℕ), (p : ℝ)⁻¹)]
    exact Finset.prod_congr rfl fun a _ ↦ unitary_mark_pair_inner _ (x a)
  simp_rw [he]
  rw [← Fintype.prod_sum (fun a (p : ↥(w.window a)) ↦
    (p.val : ℝ)⁻¹ * (unitaryMarkM w a + 1 - (p.val : ℝ)⁻¹))]
  rw [unitaryMarkWeight, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod ?_ fun a _ ↦ ?_
  · intro a _
    refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun p _ ↦ ?_)
    have hp := Nat.cast_pos (α := ℝ) |>.mpr (w.eligible a _ p.property).1.pos
    have hm := unitary_mark_m_pos w a (hw a)
    have hi : (p.val : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
      (by exact_mod_cast (w.eligible a _ p.property).1.one_lt.le)
    exact mul_nonneg (inv_pos.mpr hp).le (sub_nonneg.mpr (hi.trans
      (le_add_of_nonneg_left hm.le)))
  · have hm := unitary_mark_m_pos w a (hw a)
    apply le_trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
        (sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg p.val)))
        (inv_nonneg.mpr (Nat.cast_nonneg p.val))) (sq_nonneg _))
    rw [← Finset.sum_mul, Finset.sum_coe_sort _ (fun p : ℕ ↦ (p : ℝ)⁻¹), ← unitaryMass]
    change (unitaryMarkM w a)⁻¹ ^ 2 * (unitaryMarkM w a * (unitaryMarkM w a + 1)) ≤ _
    exact le_of_eq (by
      field_simp
      ring)

/-- The number of windows may vary with the parameter. Repeated primes
are collapsed before applying the prescribed divisibility estimate. -/
theorem unitary_mark_pair_weights {β : Type} {l : Filter β} {κ : β → Type}
    [∀ b, Fintype (κ b)] {a d : ι → ℝ}
    (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i))
    (hp : ∀ i, 2 ≤ Module.finrank ℚ (K i) → 0 < fullZetaResidue (K i))
    (hi : ∀ i, UnitaryInterval (I i) (a i) (d i))
    (hs : ∀ i, UnitaryRaySupport (q i) S)
    (W : ∀ b, UnitaryMarkWindows K S (κ b))
    (u v : ∀ b, UnitaryMarkChoice (W b)) (C : β → UnitaryLabels q) (Y : β → ι → ℝ)
    (hy : Tendsto (fun b ↦ unitaryDivScale q
      (unitaryPrescription q (unitaryMarkPairPlaces (W b) (u b) (v b))) (Y b)) l atTop)
    (hr : Tendsto (fun b ↦ unitaryMass (unitaryMarkPairPrimes (W b) (u b) (v b))) l (𝓝 0)) :
    Tendsto (fun b ↦ unitaryWeight q I (fun J ↦ ∀ p, unitaryHits q
      (unitaryMarkPairPlaces (W b) (u b) (v b) p) J) (C b) (Y b) /
        (∏ p ∈ unitaryMarkPairPrimes (W b) (u b) (v b), (p : ℝ)⁻¹)) l (𝓝 1) :=
  unitary_div_weights q I h hp hi hs (fun b ↦ unitaryMarkPairPrimes (W b) (u b) (v b))
    (fun _ ↦ unitary_mark_pair_eligible _ _ _)
    (fun b ↦ unitaryMarkPairPlaces (W b) (u b) (v b))
    (fun _ ↦ unitary_mark_pair_linear _ _ _) C Y hy hr

end Manin
