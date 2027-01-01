import Manin.UnitaryMarkMomentLimits
import Manin.UnitaryMarkUnused
import Manin.UnitaryLists

/-! §33. One marked measure on the exact grid, with arbitrary deletions.
The deleted prime weights use the full divided population. Collisions stay
in the test on the remaining marks. -/

namespace Manin

open NumberField Filter Topology Real Asymptotics
open scoped Classical nonZeroDivisors

variable {ι α : Type} [Fintype ι] [Fintype α] {K : ι → Type}
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] {S : Finset ℕ}
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)
    (W : UnitaryMarkWindows K S α) (c : UnitaryLabels q) (X : ι → ℝ)
    (hs : ∀ i, UnitaryRaySupport (q i) S)

omit [Fintype α] in
/-- Restriction preserves the original prime ideals, even at repeated labels. -/
noncomputable def unitaryMarkSlice (D : α → Prop) : UnitaryMarkWindows K S {a // D a} where
  label a := W.label a.val
  window a := W.window a.val
  eligible a := W.eligible a.val
  separate a b h := W.separate a.val b.val (fun e ↦ h (Subtype.ext e))
  place a := W.place a.val
  linear a := W.linear a.val
  labeled a := W.labeled a.val

omit [Fintype α] in
theorem unitary_mark_slice_disjoint (D : α → Prop) (a : {a // D a}) (b : {a // ¬ D a}) :
    Disjoint ((unitaryMarkSlice W D).window a)
      ((unitaryMarkSlice W (fun i ↦ ¬ D i)).window b) :=
  W.separate a.val b.val (fun e ↦ b.property (e ▸ a.property))

/-- Reindex the marked measure by a deleted subset and its complement. -/
theorem unitary_marked_slice_pair (D : α → Prop)
    (F : UnitaryMarkChoice (unitaryMarkSlice W D) →
      UnitaryMarkChoice (unitaryMarkSlice W (fun i ↦ ¬ D i)) → UnitaryTuple q → ℝ) :
    unitaryMarkedMeasure q I W c X (fun x ↦
      F (fun a ↦ x a.val) (fun b ↦ x b.val)) =
      unitaryMarkedMeasure q I (unitaryMarkJoin (unitaryMarkSlice W D)
        (unitaryMarkSlice W (fun i ↦ ¬ D i)) (unitary_mark_slice_disjoint W D)) c X
        (fun x ↦ F (fun a ↦ x (.inl a)) (fun b ↦ x (.inr b))) := by
  let U := unitaryMarkJoin (unitaryMarkSlice W D) (unitaryMarkSlice W (fun i ↦ ¬ D i))
    (unitary_mark_slice_disjoint W D)
  let e := Equiv.sumCompl D
  let r : ∀ a, ↥(W.window (e a)) ≃ ↥(U.window a) :=
    Sum.rec (fun _ ↦ Equiv.refl _) (fun _ ↦ Equiv.refl _)
  let f : UnitaryMarkChoice W ≃ UnitaryMarkChoice U :=
    (Equiv.piCongrLeft' (fun a ↦ ↥(W.window a)) e.symm).trans (Equiv.piCongrRight r)
  have hw : unitaryMarkWeight U = unitaryMarkWeight W := by
    refine Eq.trans ?_ (e.prod_comp (fun a ↦ (unitaryMarkM W a)⁻¹))
    refine Finset.prod_congr rfl ?_
    rintro (a | b) _ <;> rfl
  unfold unitaryMarkedMeasure
  congr 1
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hf (x : UnitaryMarkChoice W) :
      f x ∈ unitaryMarkChoices q U J ↔ x ∈ unitaryMarkChoices q W J := by
    rw [unitary_mem_mark_choices, unitary_mem_mark_choices]
    rw [e.surjective.forall (p := fun a ↦ unitaryHits q (W.place a (x a)) J)]
    exact forall_congr' (fun a ↦ by cases a <;> rfl)
  refine Finset.sum_bij (fun x _ ↦ f x) (fun x hx ↦ (hf x).mpr hx)
    (fun _ _ _ _ h ↦ f.injective h) ?_ ?_
  · intro y hy
    exact ⟨f.symm y, (hf _).mp (by rw [f.apply_symm_apply]; exact hy), f.apply_symm_apply y⟩
  · intro x _
    change _ = unitaryMarkWeight U * F (fun a ↦ x a.val) (fun b ↦ x b.val) J
    rw [hw]

/-- The complement marks may be summed out when a test ignores them. -/
theorem unitary_marked_slice_measure (D : α → Prop)
    (F : UnitaryMarkChoice (unitaryMarkSlice W D) → UnitaryTuple q → ℝ) :
    unitaryMarkedMeasure q I W c X (fun x ↦ F (fun a ↦ x a.val)) =
      unitaryMarkedMeasure q I (unitaryMarkJoin (unitaryMarkSlice W D)
        (unitaryMarkSlice W (fun i ↦ ¬ D i)) (unitary_mark_slice_disjoint W D)) c X
        (fun x ↦ F (fun a ↦ x (.inl a))) :=
  unitary_marked_slice_pair q I W c X D (fun x _ J ↦ F x J)

/-- The correction to independent prime weights is the ratio of the
full populations, normalized by the product of inverse divisor norms. -/
noncomputable def unitaryDeletedRatio (x : UnitaryMarkChoice W) : ℝ :=
  let A := unitaryMarkDivisor q W x
  unitaryRatio q I A c (unitaryDivClass q A c) X

include hs in
theorem unitary_deleted_normalize (x : UnitaryMarkChoice W) (t : ℝ)
    (ht : unitaryPopulation q I (unitaryFree q) (unitaryDivClass q (unitaryMarkDivisor q W x) c)
      (unitaryDivScale q (unitaryMarkDivisor q W x) X) = 0 → t = 0) :
    unitaryMarkWeight W * t / unitaryPopulation q I (unitaryFree q) c X =
      unitaryMarkProbability W x * (unitaryDeletedRatio q I W c X x *
        (t / unitaryPopulation q I (unitaryFree q) (unitaryDivClass q (unitaryMarkDivisor q W x) c)
          (unitaryDivScale q (unitaryMarkDivisor q W x) X))) := by
  let A := unitaryMarkDivisor q W x
  have hn : (∏ i, (idealNorm (A i))⁻¹) = ∏ p ∈ unitaryMarkPrimes W x, (p : ℝ)⁻¹ := by
    rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib]
    simp only [idealNorm, A]
    rw [← Nat.cast_prod, ← Nat.cast_prod]
    exact congrArg (fun n : ℕ ↦ (n : ℝ)⁻¹) (unitary_mark_divisor_norm q W hs x)
  have hr : (∏ i, (idealNorm (A i))⁻¹) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ inv_pos.mpr (zero_lt_one.trans_le (one_le_idealNorm (A i)))).ne'
  rw [unitary_mark_probability, ← hn, unitaryDeletedRatio, unitaryRatio]
  let n := unitaryPopulation q I (unitaryFree q) (unitaryDivClass q A c) (unitaryDivScale q A X)
  let m := unitaryPopulation q I (unitaryFree q) c X
  let r := ∏ i, (idealNorm (A i))⁻¹
  let k := unitaryMarkWeight W
  change k * t / m = k * r * (n / m / r * (t / n))
  by_cases hn' : n = 0
  · rw [ht hn', hn']
    simp
  by_cases hm : m = 0
  · simp [hm]
  have hr' : r ≠ 0 := hr
  field_simp
  ring

include hs in
/-- Exact deletion for the original marked measure. The remaining marks
are sampled in the full divided box with the stated collision test. -/
theorem unitary_marked_delete (D : α → Prop)
    (F : UnitaryMarkChoice (unitaryMarkSlice W D) → UnitaryTuple q → ℝ) :
    let w := unitaryMarkSlice W D
    let v := unitaryMarkSlice W (fun i ↦ ¬ D i)
    unitaryMarkedMeasure q I W c X (fun x ↦ unitaryHitTest q w (fun a ↦ x a.val)
      (F (fun a ↦ x a.val))) =
      ∑ x : UnitaryMarkChoice w, unitaryMarkProbability w x *
        (unitaryDeletedRatio q I w c X x *
          unitaryMarkedMeasure q I v (unitaryDivClass q (unitaryMarkDivisor q w x) c)
            (unitaryDivScale q (unitaryMarkDivisor q w x) X) (fun _ M ↦
              if ∀ p ∈ unitaryMarkPrimes w x, ¬ p ∣ unitaryTupleNorm q M then F x M else 0)) := by
  intro w v
  rw [unitary_marked_slice_measure q I W c X D (fun x ↦ unitaryHitTest q w x (F x)),
    unitary_marked_partial_reinsert q I w v (unitary_mark_slice_disjoint W D) c X hs F,
    Finset.sum_div]
  refine Finset.sum_congr ?_ fun x _ ↦ ?_
  · ext
    simp
  rw [unitary_marked_forget]
  simp only [mul_ite, mul_zero, ← Finset.sum_filter, Finset.filter_filter]
  refine (unitary_deleted_normalize q I w c X hs x _ ?_).trans ?_
  · intro ht
    unfold unitaryPopulation at ht
    rw [Nat.cast_eq_zero, Finset.card_eq_zero] at ht
    apply Finset.sum_eq_zero
    intro M hM
    have hm := Finset.mem_filter.mp hM
    exact (Finset.not_mem_empty M (ht ▸ Finset.mem_filter.mpr ⟨hm.1, hm.2.1⟩)).elim
  · congr 3
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext
    simp [unitaryResidual]

variable {a b : ι → ℝ}
    (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i))
    (hp : ∀ i, 2 ≤ Module.finrank ℚ (K i) → 0 < fullZetaResidue (K i))
    (hi : ∀ i, UnitaryInterval (I i) (a i) (b i))

include hs h hp hi in
private theorem deleted_threshold {ε : ℝ} (he : 0 < ε) :
    ∃ T : ι → ℝ, ∀ (A : UnitaryTuple q) (c : UnitaryLabels q) (X : ι → ℝ),
      T ≤ unitaryDivScale q A X →
      |unitaryRatio q I A c (unitaryDivClass q A c) X - 1| ≤ ε := by
  let β := UnitaryTuple q × UnitaryLabels q × (ι → ℝ)
  let Y := fun z : β ↦ unitaryDivScale q z.1 z.2.2
  have ht := unitary_ratio q I h hp hi hs (fun z : β ↦ z.1) (fun z ↦ z.2.1)
    (fun z ↦ unitaryDivClass q z.1 z.2.1) (fun z ↦ z.2.2) (tendsto_comap (f := Y))
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_comap.mp
    (Metric.tendsto_nhds.mp ht ε he))
  refine ⟨T, fun A c X hx ↦ ?_⟩
  have hl := hT _ hx (A, c, X) rfl
  rw [Real.dist_eq] at hl
  exact hl.le

/-- For every deleted sublist, the independent weights sum to one.
The actual outer weights are uniformly within relative error ε. -/
def UnitaryDeletedBounds (ε : ℝ) : Prop :=
  (∑ x : UnitaryMarkChoice W, unitaryMarkProbability W x) = 1 ∧
  (∀ x : UnitaryMarkChoice W, |unitaryDeletedRatio q I W c X x - 1| ≤ ε) ∧
  |(∑ x : UnitaryMarkChoice W, unitaryMarkProbability W x *
    unitaryDeletedRatio q I W c X x) - 1| ≤ ε

private theorem deleted_bounds (hw : ∀ i, (W.window i).Nonempty) {ε : ℝ}
    (hr : ∀ x : UnitaryMarkChoice W, |unitaryDeletedRatio q I W c X x - 1| ≤ ε) :
    UnitaryDeletedBounds q I W c X ε := by
  have hp' := unitary_mark_probability_sum W hw
  refine ⟨hp', hr, ?_⟩
  rw [← hp', ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x : UnitaryMarkChoice W, unitaryMarkProbability W x * ε := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [← mul_sub_one, abs_mul, abs_of_nonneg (unitary_mark_probability_nonneg W x)]
      exact mul_le_mul_of_nonneg_left (hr x) (unitary_mark_probability_nonneg W x)
    _ = ε := by rw [← Finset.sum_mul, hp', one_mul]

variable {κ : Type} [Fintype κ] (ℓ : κ → (ι → ℝ) →L[ℝ] ℝ) {ζ : ℝ}

omit [Fintype κ] in
include hs in
private theorem slice_margins {L : ℝ} (hL : 0 < L) (hx : UnitaryMargins ℓ ζ (exp L) X)
    {η : ℝ}
    (hm : ∀ (B : ℝ) (X D : ι → ℝ), 1 < B → UnitaryMargins ℓ ζ B X →
      (∀ i, 1 ≤ D i ∧ log (D i) ≤ η * log B) →
      UnitaryMargins ℓ (ζ / 2) B (fun i ↦ X i / D i))
    (hw : ∀ a, (W.window a).Nonempty)
    (hl : ∀ x : UnitaryMarkChoice W, (∑ p ∈ unitaryMarkPrimes W x, log (p : ℝ)) < η * L)
    (D : α → Prop) (x : UnitaryMarkChoice (unitaryMarkSlice W D)) :
    UnitaryMargins ℓ (ζ / 2) (exp L)
      (unitaryDivScale q (unitaryMarkDivisor q (unitaryMarkSlice W D) x) X) := by
  let w := unitaryMarkSlice W D
  let y : UnitaryMarkChoice W := fun a ↦
    if ha : D a then x ⟨a, ha⟩ else ⟨_, (hw a).choose_spec⟩
  have hsub : unitaryMarkPrimes w x ⊆ unitaryMarkPrimes W y := by
    intro p hp'
    obtain ⟨a, rfl⟩ := (unitary_mem_mark_primes w x).mp hp'
    exact (unitary_mem_mark_primes W y).mpr ⟨a.val, by simp [y, a.property]⟩
  have hcost : (∑ p ∈ unitaryMarkPrimes w x, log (p : ℝ)) ≤ η * L := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_).trans (hl y).le
    exact fun p hp' _ ↦ log_nonneg (by exact_mod_cast (unitary_mark_eligible W y p hp').1.one_lt.le)
  rw [unitaryMarkDivisor, unitary_mark_scale q hs]
  apply hm _ X _ (one_lt_exp_iff.mpr hL) hx
  intro i
  let f := fun a ↦ if w.label a = i then ((x a).val : ℝ) else 1
  have hf (a : {a // D a}) : 1 ≤ f a := by
    dsimp only [f]
    split
    · exact_mod_cast (w.eligible a _ (x a).property).1.one_lt.le
    · exact le_rfl
  change 1 ≤ ∏ a, f a ∧ log (∏ a, f a) ≤ _
  refine ⟨?_, ?_⟩
  · exact Finset.prod_const_one.symm.trans_le (Finset.prod_le_prod
      (fun _ _ ↦ zero_le_one) (fun a _ ↦ hf a))
  rw [log_prod _ _ (fun a _ ↦ (zero_lt_one.trans_le (hf a)).ne'), log_exp]
  rw [unitaryMarkPrimes, Finset.sum_image (unitary_mark_injective w x).injOn] at hcost
  refine (Finset.sum_le_sum (fun a _ ↦ ?_)).trans hcost
  dsimp only [f]
  split
  · exact le_rfl
  · rw [log_one]
    exact log_nonneg (by exact_mod_cast (w.eligible a _ (x a).property).1.one_lt.le)

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {N : ℕ} {block : α → ℕ} (g : UnitaryFixed E S N block)

/-- One choice of grid and one marked measure work for all classes,
all admissible scales and all subsets of the round and slot indices. -/
def UnitaryRoundBounds (N : ℕ) (ζ : ℝ) {m : ℕ} (V : UnitaryMarkWindows K S (Fin m × α))
    (L ε C : ℝ) : Prop :=
  (∀ i, (V.window i).Nonempty ∧
    ∀ p ∈ V.window i, exp (L ^ unitaryScaleBeta N) < (p : ℝ)) ∧
  (∀ x y : UnitaryMarkChoice V,
    (∑ p ∈ unitaryMarkPairPrimes V x y, log (p : ℝ)) < ε * L) ∧
  ∀ (c : UnitaryLabels q) (X : ι → ℝ), UnitaryMargins ℓ ζ (exp L) X →
    UnitaryMarkMomentBounds q I V c X ε ∧
    (∀ F : UnitaryTuple q → ℝ, (∀ J, |F J| ≤ 1) →
      |unitaryMarkedMeasure q I V c X (fun _ ↦ F) - unitaryMarkAverage q I c X F| ≤ ε) ∧
    (∀ x y : UnitaryMarkChoice V, UnitaryMargins ℓ (ζ / 2) (exp L)
      (unitaryDivScale q (unitaryPrescription q (unitaryMarkPairPlaces V x y)) X)) ∧
    ∀ D : Fin m × α → Prop,
      let w := unitaryMarkSlice V D
      let v := unitaryMarkSlice V (fun i ↦ ¬ D i)
      UnitaryDeletedBounds q I w c X ε ∧
      (∀ x : UnitaryMarkChoice w, UnitaryMargins ℓ (ζ / 2) (exp L)
        (unitaryDivScale q (unitaryMarkDivisor q w x) X)) ∧
      unitaryUnusedMeasure q w v X (fun _ _ ↦ 1) ≤ C

private theorem round_prime {m k : ℕ} {L s : ℝ} (hL : 0 < L) (hs' : 0 < s)
    (hf : s * (1 + unitaryScaleBeta N / 2)^m = (1 - unitaryScaleBeta N) * log L)
    (hk : k < m) (i : α) {p : ℕ}
    (hp' : p ∈ unitaryFixedSlot g L (s * (1 + unitaryScaleBeta N / 2)^k) i) :
    exp (L ^ unitaryScaleBeta N) < (p : ℝ) := by
  have hr : 1 < 1 + unitaryScaleBeta N / 2 :=
    lt_add_of_pos_right _ (half_pos (unitary_beta_range N).1)
  have ht := (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hr hk) hs').trans_eq hf
  have ht' : 0 ≤ s * (1 + unitaryScaleBeta N / 2)^k :=
    mul_nonneg hs'.le (pow_nonneg (zero_lt_one.trans hr).le _)
  have hb : g.b i ≤ 1 := (g.bounds i).2.2.trans (sub_le_self _
    (by unfold unitaryBlockStart unitaryBlockWidth; positivity))
  have hlog := (unitary_slot_bounds hp').2.1
  have hpos : 0 < (p : ℝ) := Nat.cast_pos.mpr (unitary_slot_bounds hp').1.1.1.pos
  apply (lt_log_iff_exp_lt hpos).mp
  refine lt_of_lt_of_le ?_ hlog
  rw [rpow_def_of_pos hL, ← exp_log hL, log_exp, ← exp_add, exp_lt_exp]
  nlinarith only [ht, mul_le_mul_of_nonneg_right hb ht']

/-- Each slot admits zero, one or two divisions, with 1 standing for
an empty choice. Count both logarithms even for repeated primes. -/
theorem unitary_mark_round_cost {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s : ℝ in atTop, ∀ (m : ℕ) (L : ℝ), 0 < L →
      ∀ p : ℕ → α → Fin 2 → ℕ,
        (∀ k < m, ∀ i d, p k i d = 1 ∨
          p k i d ∈ unitaryFixedSlot g L (s * (1 + unitaryScaleBeta N / 2)^k) i) →
        (∑ k ∈ Finset.range m, ∑ i, ∑ d, log (p k i d : ℝ)) < ε * L := by
  have hr : 1 < 1 + unitaryScaleBeta N / 2 :=
    lt_add_of_pos_right _ (half_pos (unitary_beta_range N).1)
  filter_upwards [unitary_round_log_loss_small α hr he, eventually_ge_atTop (0 : ℝ)]
    with s hl hs'
  intro m L hL p hp'
  refine hl m L hL p fun k hk i d ↦ ?_
  rcases hp' k hk i d with h | h
  · rw [h, Nat.cast_one, log_one]
    exact (mul_pos hL (exp_pos _)).le
  refine (unitary_slot_bounds h).2.2.le.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr ?_) hL.le)
  have ht : 0 ≤ s * (1 + unitaryScaleBeta N / 2)^k :=
    mul_nonneg hs' (pow_nonneg (zero_lt_one.trans hr).le _)
  linarith only [mul_le_mul_of_nonneg_right (g.lower i) ht]

include hs h hp hi in
/-- The same grids work at every tolerance. Each round also retains
the dyadic scale witnesses for every choice of the marked primes. -/
theorem unitary_mark_round_limits (hz : 0 < ζ)
    {u : ℝ → ℝ} (hu : Tendsto u atTop atTop) (ho : u =o[atTop] log)
    {d : ℕ} (hd : 1 + unitaryScaleBeta N / 2 < 0.9 * (1 + unitaryScaleBeta N / 2)^d) :
    ∃ (m : ℝ → ℕ) (s : ℝ → ℝ) (C : ℝ), 0 < C ∧ Tendsto s atTop atTop ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop,
        0 < s L ∧ s L * (1 + unitaryScaleBeta N / 2)^(m L) = (1 - unitaryScaleBeta N) * log L ∧
        (∀ p : ℕ → α → Fin 2 → ℕ,
          (∀ k < m L, ∀ i d, p k i d = 1 ∨
            p k i d ∈ unitaryFixedSlot g L (s L * (1 + unitaryScaleBeta N / 2)^k) i) →
          (∑ k ∈ Finset.range (m L), ∑ i, ∑ d, log (p k i d : ℝ)) < ε * L) ∧
        ∀ V : UnitaryMarkWindows K S (Fin (m L) × α),
          V.window = (fun i ↦ unitaryFixedSlot g L
            (s L * (1 + unitaryScaleBeta N / 2)^i.1.val) i.2) →
          UnitaryRoundBounds q I ℓ N ζ V L ε C ∧
          ∀ (x : UnitaryMarkChoice V) (k : Fin (m L)), ∃ R,
            UnitaryListScales g L (s L * (1 + unitaryScaleBeta N / 2)^k.val) R ∧
            ∀ i, (x (k,i)).val ∈ unitaryWindow (unitarySplit E \ (S : Set ℕ)) (R i) (2 * R i) := by
  obtain ⟨m, s, ht, hg⟩ := unitary_mark_grid_limits q I h hp hi hs g ℓ hz hu ho hd
  obtain ⟨C, hc, hb⟩ := unitary_unused_mass q hs h
  obtain ⟨η, hη, hm⟩ := unitary_margin_loss ℓ hz
  refine ⟨m, s, C, hc, ht, fun ε he ↦ ?_⟩
  obtain ⟨T, hT⟩ := deleted_threshold q I hs h hp hi he
  have htop : Tendsto (fun L ↦ exp L ^ (ζ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hz)).comp tendsto_exp_atTop
  have htop' := Filter.eventually_all.mpr fun i ↦ htop.eventually (eventually_ge_atTop (T i))
  filter_upwards [hg ε he, ht.eventually (unitary_mark_grid_loss (K := K) g (lt_min he hη)),
    ht.eventually (unitary_mark_round_cost g he), ht.eventually (eventually_gt_atTop 0),
    htop', eventually_gt_atTop (0 : ℝ)] with L hgrid hcost hpad hpos htopL hL
  refine ⟨hpos, hgrid.1, hpad (m L) L hL, fun V hv ↦ ?_⟩
  have hdata := hgrid.2 V hv
  have hn := fun i ↦ (hdata.1 i).1
  have hl (x y : UnitaryMarkChoice V) := hcost (m L) L hL V hv x y
  refine ⟨⟨fun i ↦ ⟨hn i, fun p hp' ↦ ?_⟩, fun x y ↦
    (hl x y).trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hL.le), ?_⟩, ?_⟩
  · rw [hv] at hp'
    exact round_prime g hL hpos hgrid.1 i.1.isLt i.2 hp'
  · intro c X hx
    obtain ⟨_, hpair, hmoment⟩ := hdata.2.2.2.2 c X hx
    refine ⟨hmoment, fun F hF ↦
      (unitary_mark_forget_error q I V c X F hF).trans hmoment.2.2.2, hpair, fun D ↦ ?_⟩
    have hsingle (x : UnitaryMarkChoice V) :
        (∑ p ∈ unitaryMarkPrimes V x, log (p : ℝ)) < η * L := by
      rw [← unitary_mark_diagonal_primes]
      exact (hl x x).trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hL.le)
    have hdiv := slice_margins q V X hs ℓ hL hx hm hn hsingle D
    have hX (i : ι) := (rpow_pos_of_pos (exp_pos L) ζ).trans_le (hx.1 i).1
    exact ⟨deleted_bounds q I _ c X (fun i ↦ hn i.val)
      (fun x ↦ hT _ c X fun i ↦ (htopL i).trans ((hdiv x).1 i).1), hdiv,
      hb _ _ X hX (fun i ↦ hn i.val) (fun i ↦ hn i.val)⟩
  · intro x k
    refine unitary_list_scales g (fun i ↦ (x (k,i)).val) fun i ↦ ?_
    rw [← congrFun hv (k,i)]
    exact (x (k,i)).property

end Manin
