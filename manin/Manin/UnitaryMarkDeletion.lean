import Manin.UnitaryMarkRounds

/-! §33. Delete a prescribed subset of the intervening rounds, then
retain only the active slots at the current round. The unused hit ratios
are integrated at the residual tuple. All prime laws precede restriction
by residual collisions. The depth and local coset estimates are separate. -/

namespace Manin

open NumberField Filter Real Topology Asymptotics
open scoped Classical nonZeroDivisors

variable {ι α : Type} [Fintype ι] [Fintype α] {K : ι → Type}
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] {S : Finset ℕ}
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)
    (W : UnitaryMarkWindows K S α) (c : UnitaryLabels q) (X : ι → ℝ)
    (hs : ∀ i, UnitaryRaySupport (q i) S)

include hs in
/-- Prescribed deletions preserve the entire complementary marked law.
The test can depend on every remaining mark and on the divided tuple. -/
theorem unitary_marked_delete_pair (D : α → Prop)
    (F : UnitaryMarkChoice (unitaryMarkSlice W D) →
      UnitaryMarkChoice (unitaryMarkSlice W (fun i ↦ ¬ D i)) → UnitaryTuple q → ℝ) :
    let w := unitaryMarkSlice W D
    let v := unitaryMarkSlice W (fun i ↦ ¬ D i)
    unitaryMarkedMeasure q I W c X (fun x ↦ unitaryHitTest q w (fun a ↦ x a.val)
      (F (fun a ↦ x a.val) (fun b ↦ x b.val))) =
      ∑ x : UnitaryMarkChoice w, unitaryMarkProbability w x *
        (unitaryDeletedRatio q I w c X x *
          unitaryMarkedMeasure q I v (unitaryDivClass q (unitaryMarkDivisor q w x) c)
            (unitaryDivScale q (unitaryMarkDivisor q w x) X) (fun y M ↦
              if ∀ p ∈ unitaryMarkPrimes w x, ¬ p ∣ unitaryTupleNorm q M then F x y M else 0)) := by
  intro w v
  let hd := unitary_mark_slice_disjoint W D
  let U := unitaryMarkJoin w v hd
  let e : UnitaryMarkChoice U ≃ UnitaryMarkChoice w × UnitaryMarkChoice v :=
    Equiv.sumPiEquivProdPi fun i ↦ ↥(U.window i)
  have he (J : UnitaryTuple q) (x : UnitaryMarkChoice U) :
      x ∈ unitaryMarkChoices q U J ↔
        (e x).1 ∈ unitaryMarkChoices q w J ∧ (e x).2 ∈ unitaryMarkChoices q v J := by
    simp only [unitary_mem_mark_choices, Sum.forall]
    rfl
  rw [unitary_marked_slice_pair q I W c X D (fun x y ↦ unitaryHitTest q w x (F x y))]
  unfold unitaryMarkedMeasure
  have hw : unitaryMarkWeight U = unitaryMarkWeight w * unitaryMarkWeight v :=
    Fintype.prod_sum_type _
  have hf (J : UnitaryTuple q) : unitaryMarkChoices q w J =
      Finset.univ.filter (fun x ↦ x ∈ unitaryMarkChoices q w J) := by simp
  have ht (J : UnitaryTuple q) :
      (∑ x ∈ unitaryMarkChoices q U J, unitaryMarkWeight U *
        unitaryHitTest q w (e x).1 (F (e x).1 (e x).2) J) =
      ∑ x ∈ unitaryMarkChoices q w J, unitaryMarkWeight w *
        ∑ y ∈ unitaryMarkChoices q v J, unitaryMarkWeight v * unitaryHitTest q w x (F x y) J := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product (f := fun z : UnitaryMarkChoice w × UnitaryMarkChoice v ↦
      unitaryMarkWeight w * (unitaryMarkWeight v * unitaryHitTest q w z.1 (F z.1 z.2) J))]
    refine Finset.sum_bij (fun x _ ↦ e x)
      (fun x hx ↦ Finset.mem_product.mpr ((he J x).mp hx)) (fun _ _ _ _ h ↦ e.injective h) ?_ ?_
    · intro z hz
      exact ⟨e.symm z, (he J _).mpr (by rw [e.apply_symm_apply]; exact Finset.mem_product.mp hz),
        e.apply_symm_apply z⟩
    · intro x _
      rw [hw, mul_assoc]
  change (∑ J ∈ _, ∑ x ∈ unitaryMarkChoices q U J, unitaryMarkWeight U *
    unitaryHitTest q w (e x).1 (F (e x).1 (e x).2) J) / _ = _
  conv_lhs =>
    arg 1
    arg 2
    ext J
    rw [ht, hf, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr ?_ fun x _ ↦ ?_
  · ext
    simp
  rw [← Finset.sum_filter, ← Finset.mul_sum, unitary_mark_reinsert q I w c X hs x]
  have hu (M : UnitaryTuple q) :
      unitaryMarkChoices q v (unitaryTimes q (unitaryMarkDivisor q w x) M) =
        unitaryMarkChoices q v M := by
    ext y
    simp only [unitary_mem_mark_choices, unitary_unused_hits q w v hd hs x M]
  have hc (M : UnitaryTuple q) :
      (∑ y ∈ unitaryMarkChoices q v M, unitaryMarkWeight v *
        (if ∀ p ∈ unitaryMarkPrimes w x, ¬ p ∣ unitaryTupleNorm q M then F x y M else 0)) =
        if ∀ p ∈ unitaryMarkPrimes w x, ¬ p ∣ unitaryTupleNorm q M then
          ∑ y ∈ unitaryMarkChoices q v M, unitaryMarkWeight v * F x y M else 0 := by
    by_cases h : ∀ p ∈ unitaryMarkPrimes w x, ¬ p ∣ unitaryTupleNorm q M <;> simp [h]
  simp only [hu, unitary_hit_test_times, hc, ← Finset.sum_filter, Finset.filter_filter]
  refine (unitary_deleted_normalize q I w c X hs x _ ?_).trans ?_
  · intro hn
    unfold unitaryPopulation at hn
    rw [Nat.cast_eq_zero, Finset.card_eq_zero] at hn
    apply Finset.sum_eq_zero
    intro M hM
    have hm := Finset.mem_filter.mp hM
    exact (Finset.not_mem_empty M (hn ▸ Finset.mem_filter.mpr ⟨hm.1, hm.2.1⟩)).elim
  · congr 3
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext
    simp [unitaryResidual]

variable {β γ : Type} [Fintype β] [Fintype γ]
    (w : UnitaryMarkWindows K S β) (v : UnitaryMarkWindows K S γ)

/-- Independent deleted primes, then the outer measure on active dyadic
blocks and residual tuples. The unused marks contribute their hit ratios. -/
noncomputable def unitaryDeletionOuter
    (G : UnitaryMarkChoice W → (β → ℝ) → UnitaryTuple q → ℝ) : ℝ :=
  ∑ x : UnitaryMarkChoice W, unitaryMarkProbability W x *
    unitaryUnusedMeasure q w v (unitaryDivScale q (unitaryMarkDivisor q W x) X) (G x)

/-- The active prime law is conditional on the selected blocks. -/
noncomputable def unitaryDeletionAverage
    (F : UnitaryMarkChoice W → UnitaryMarkChoice w → UnitaryTuple q → ℝ) : ℝ :=
  ∑ x : UnitaryMarkChoice W, unitaryMarkProbability W x *
    unitaryUnusedAverage q w v (unitaryDivScale q (unitaryMarkDivisor q W x) X) (F x)

private theorem deletion_weight_nonneg (x : UnitaryMarkChoice W) :
    0 ≤ unitaryMarkWeight W :=
  Finset.prod_nonneg fun a _ ↦ inv_nonneg.mpr
    (unitary_mark_m_pos W a ⟨_, (x a).property⟩).le

include hs in
/-- Domination of the original test uses the divided classes and scales.
Dropping the deleted collision filter is valid for nonnegative tests. -/
theorem unitary_deletion_domination (D : α → Prop) (A : {a // ¬ D a} → Prop)
    {C ε : ℝ} (hε : 0 < ε) (hd : UnitaryDeletedBounds q I
      (unitaryMarkSlice W D) c X ε)
    (hb : ∀ x : UnitaryMarkChoice (unitaryMarkSlice W D),
      let d := unitaryMarkSlice W D
      let u := unitaryMarkSlice W (fun i ↦ ¬ D i)
      let a := unitaryMarkSlice u A
      let b := unitaryMarkSlice u (fun i ↦ ¬ A i)
      let Y := unitaryDivScale q (unitaryMarkDivisor q d x) X
      ∀ F : UnitaryMarkChoice a → UnitaryTuple q → ℝ, (∀ y M, 0 ≤ F y M) →
        unitaryMarkedMeasure q I (unitaryMarkJoin a b (unitary_mark_slice_disjoint u A))
          (unitaryDivClass q (unitaryMarkDivisor q d x) c) Y
          (fun y ↦ unitaryHitTest q a (fun i ↦ y (.inl i)) (F (fun i ↦ y (.inl i)))) ≤
          C * unitaryUnusedAverage q a b Y F) :
    let d := unitaryMarkSlice W D
    let u := unitaryMarkSlice W (fun i ↦ ¬ D i)
    let a := unitaryMarkSlice u A
    let b := unitaryMarkSlice u (fun i ↦ ¬ A i)
    ∀ F : UnitaryMarkChoice d → UnitaryMarkChoice a → UnitaryTuple q → ℝ,
      (∀ x y M, 0 ≤ F x y M) →
      unitaryMarkedMeasure q I W c X (fun z ↦ unitaryHitTest q d (fun i ↦ z i.val)
        (unitaryHitTest q a (fun i ↦ z i.val.val)
          (F (fun i ↦ z i.val) (fun i ↦ z i.val.val)))) ≤
        (1 + ε) * C * unitaryDeletionAverage q d X a b F := by
  intro d u a b F hF
  let G := fun (x : UnitaryMarkChoice d) (y : UnitaryMarkChoice u) ↦
    unitaryHitTest q a (fun i ↦ y i.val) (F x (fun i ↦ y i.val))
  rw [unitary_marked_delete_pair q I W c X hs D G, unitaryDeletionAverage, Finset.mul_sum]
  dsimp only
  change (∑ x : UnitaryMarkChoice d, unitaryMarkProbability d x *
    (unitaryDeletedRatio q I d c X x *
      unitaryMarkedMeasure q I u (unitaryDivClass q (unitaryMarkDivisor q d x) c)
        (unitaryDivScale q (unitaryMarkDivisor q d x) X) (fun y M ↦
          if ∀ p ∈ unitaryMarkPrimes d x, ¬ p ∣ unitaryTupleNorm q M then G x y M else 0))) ≤ _
  refine le_trans (Finset.sum_le_sum (s := Finset.univ) (f := fun x : UnitaryMarkChoice d ↦
    unitaryMarkProbability d x * (unitaryDeletedRatio q I d c X x *
      unitaryMarkedMeasure q I u (unitaryDivClass q (unitaryMarkDivisor q d x) c)
        (unitaryDivScale q (unitaryMarkDivisor q d x) X) (fun y M ↦
          if ∀ p ∈ unitaryMarkPrimes d x, ¬ p ∣ unitaryTupleNorm q M then G x y M else 0)))
    (g := fun x ↦ (1 + ε) * C * (unitaryMarkProbability d x *
      unitaryUnusedAverage q a b (unitaryDivScale q (unitaryMarkDivisor q d x) X) (F x))) ?_) ?_
  swap
  · refine le_of_eq (Finset.sum_congr ?_ fun _ _ ↦ rfl)
    ext
    simp
  intro x _
  let Y := unitaryDivScale q (unitaryMarkDivisor q d x) X
  let e := unitaryDivClass q (unitaryMarkDivisor q d x) c
  have hg (y : UnitaryMarkChoice u) (M : UnitaryTuple q) : 0 ≤ G x y M := by
    unfold G unitaryHitTest
    split
    · exact hF _ _ _
    · exact le_rfl
  have h₁ : unitaryMarkedMeasure q I u e Y (fun y M ↦
      if ∀ p ∈ unitaryMarkPrimes d x, ¬ p ∣ unitaryTupleNorm q M then G x y M else 0) ≤
      unitaryMarkedMeasure q I u e Y (G x) := by
    unfold unitaryMarkedMeasure
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun M _ ↦
      Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ (deletion_weight_nonneg u y))
      (Nat.cast_nonneg _)
    dsimp only
    split
    · exact le_rfl
    · exact hg y M
  have h₂ : unitaryMarkedMeasure q I u e Y (G x) ≤ C * unitaryUnusedAverage q a b Y (F x) := by
    rw [show G x = fun y ↦ unitaryHitTest q a (fun i ↦ y i.val) (F x (fun i ↦ y i.val)) from rfl,
      unitary_marked_slice_measure q I u e Y A (fun y ↦ unitaryHitTest q a y (F x y))]
    exact hb x (F x) (hF x)
  have hr : 0 ≤ unitaryDeletedRatio q I d c X x :=
    div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (zero_lt_one.trans_le (one_le_idealNorm _)).le)
  have hr' : unitaryDeletedRatio q I d c X x ≤ 1 + ε := by
    linarith only [(abs_le.mp (hd.2.1 x)).2]
  dsimp only
  rw [mul_left_comm ((1 + ε) * C), mul_assoc (1 + ε)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hr' (h₁.trans h₂)
    (unitary_marked_nonneg q I u e Y _ fun y M ↦ by split <;> first | exact hg y M | exact le_rfl)
    (by positivity)) (unitary_mark_probability_nonneg d x)


/-- Even when there are no active slots, the conditional prime law has
mass one before restriction. This identity preserves all unused densities. -/
theorem unitary_deletion_average_eq
    (F : UnitaryMarkChoice W → UnitaryMarkChoice w → UnitaryTuple q → ℝ) :
    unitaryDeletionAverage q W X w v F =
      unitaryDeletionOuter q W X w v (fun x z M ↦
        ∑ y ∈ unitaryBlockChoices w z, unitaryBlockProbability w z y *
          unitaryEnlargedTest q w (F x) y M) := by
  unfold unitaryDeletionAverage unitaryDeletionOuter unitaryUnusedAverage
    unitaryUnusedMeasure unitaryEnlargedAverage unitaryEnlargedMeasure
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
  congr 1
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  unfold unitaryEnlargedTest
  split
  · ring
  · simp

/-- The outer mass bound uses only the independent deleted prime
normalization and the unrestricted residual bound. -/
theorem unitary_deletion_outer_mass {C : ℝ}
    (hw : ∀ i, (W.window i).Nonempty)
    (hb : ∀ x : UnitaryMarkChoice W, let Y := unitaryDivScale q (unitaryMarkDivisor q W x) X
      0 ≤ unitaryUnusedMeasure q w v Y (fun _ _ ↦ 1) ∧
      unitaryUnusedMeasure q w v Y (fun _ _ ↦ 1) ≤ C) :
    0 ≤ unitaryDeletionOuter q W X w v (fun _ _ _ ↦ 1) ∧
      unitaryDeletionOuter q W X w v (fun _ _ _ ↦ 1) ≤ C := by
  unfold unitaryDeletionOuter
  refine ⟨Finset.sum_nonneg fun x _ ↦
    mul_nonneg (unitary_mark_probability_nonneg W x) (hb x).1, ?_⟩
  calc
    _ ≤ ∑ x : UnitaryMarkChoice W, unitaryMarkProbability W x * C :=
      Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
        (hb x).2 (unitary_mark_probability_nonneg W x)
    _ = C := by rw [← Finset.sum_mul, unitary_mark_probability_sum W hw, one_mul]

/-- Every residual tuple in an enlarged box has norm product bounded by
the product of the original scales times a fixed power of two. -/
theorem unitary_deletion_residual_norm (x : UnitaryMarkChoice W) (z : β → ℝ)
    (hz : z ∈ unitaryMarkBlocks w)
    (M : UnitaryTuple q) (hM : M ∈ unitaryEnlarged q w.label z
      (unitaryDivScale q (unitaryMarkDivisor q W x) X)) (hX : ∀ i, 0 < X i) :
    (unitaryTupleNorm q M : ℝ) ≤ 2 ^ Fintype.card ι * unitaryVolume X := by
  let Y := unitaryDivScale q (unitaryMarkDivisor q W x) X
  have hy (i : ι) : 0 < Y i :=
    div_pos (hX i) (zero_lt_one.trans_le (one_le_idealNorm _))
  have hm (i : ι) : idealNorm (M i) ≤ 2 * X i := by
    have h := (mem_normWindow _ _ _).mp (Fintype.mem_piFinset.mp hM i)
    refine h.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    apply le_trans (div_le_self (hy i).le ?_) (div_le_self (hX i).le (one_le_idealNorm _))
    refine Finset.prod_const_one.symm.trans_le (Finset.prod_le_prod (fun _ _ ↦ zero_le_one)
      fun j _ ↦ ?_)
    split
    · obtain ⟨p, hp, he⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp hz j)
      rw [← he, unitaryMarkEndpoint]
      exact one_le_pow₀ (by norm_num)
    · exact le_rfl
  rw [unitaryTupleNorm, Nat.cast_prod, unitaryVolume, ← Finset.card_univ, ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ hm i

section Rounds

variable {m : ℕ} (V : UnitaryMarkWindows K S (Fin m × α))

/-- The intervening indices are strictly after k and strictly before k+h. -/
noncomputable def unitaryIntervening (k h : ℕ) : Finset (Fin m × α) :=
  Finset.univ.filter fun i ↦ k < i.1.val ∧ i.1.val < k + h

/-- Only a selected copy of the slots at k is active. All other
undeleted indices, including those after the last active round, are unused. -/
def unitaryActive (k : ℕ) (P : α → Prop) (D : Fin m × α → Prop)
    (i : {i // ¬ D i}) : Prop := i.val.1.val = k ∧ P i.val.2

theorem unitary_intervening_card (k h : ℕ) :
    (unitaryIntervening (m := m) (α := α) k h).card ≤ (h - 1) * Fintype.card α := by
  let T := unitaryIntervening (m := m) (α := α) k h
  let f : ↥T → Fin (h - 1) × α := fun i ↦
    (⟨i.val.1.val - (k + 1), by
      have hi := (Finset.mem_filter.mp i.property).2
      omega⟩, i.val.2)
  have hf : Function.Injective f := by
    intro i j he
    have hi := (Finset.mem_filter.mp i.property).2
    have hj := (Finset.mem_filter.mp j.property).2
    have h₁ := congrArg (fun a : Fin (h - 1) × α ↦ a.1.val) he
    have h₂ := congrArg Prod.snd he
    exact Subtype.ext (Prod.ext (Fin.ext (by dsimp [f] at h₁; omega)) h₂)
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

theorem unitary_active_card (k : ℕ) (P : α → Prop) (D : Fin m × α → Prop) :
    Fintype.card {i // unitaryActive k P D i} ≤ Fintype.card α := by
  refine Fintype.card_le_of_injective (fun i ↦ i.val.val.2) ?_
  intro i j he
  exact Subtype.ext (Subtype.ext (Prod.ext
    (Fin.ext (i.property.1.trans j.property.1.symm)) he))

/-- The powerset includes the empty deletion, even when k+1 is the
last round or the interval is empty. -/
theorem unitary_deletion_count (k h : ℕ) :
    (unitaryIntervening (m := m) (α := α) k h).powerset.card ≤
      2 ^ ((h - 1) * Fintype.card α) := by
  rw [Finset.card_powerset]
  exact Nat.pow_le_pow_right (by norm_num) (unitary_intervening_card k h)

/-- The initial test covers round zero through round h-1. -/
theorem unitary_initial_deletion_count (h : ℕ) :
    (Finset.univ.filter fun i : Fin m × α ↦ i.1.val < h).powerset.card ≤
      2 ^ (h * Fintype.card α) := by
  let T := Finset.univ.filter fun i : Fin m × α ↦ i.1.val < h
  let f : ↥T → Fin h × α := fun i ↦ (⟨i.val.1.val, (Finset.mem_filter.mp i.property).2⟩, i.val.2)
  have hf : Function.Injective f := by
    intro i j he
    exact Subtype.ext (Prod.ext (Fin.ext (congrArg (fun a : Fin h × α ↦ a.1.val) he))
      (congrArg (fun a : Fin h × α ↦ a.2) he))
  rw [Finset.card_powerset]
  apply Nat.pow_le_pow_right (by norm_num)
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_injective f hf


variable {κ : Type} [Fintype κ] (ℓ : κ → (ι → ℝ) →L[ℝ] ℝ)
    {ζ : ℝ} {N : ℕ} {L ε C : ℝ}

/-- The arithmetic inputs for a single transition, before any depth or
coset comparison. The active prime law is normalized on every block
and the original marked mass is bounded by the outer average. -/
def UnitaryTransitionBounds (ζ L ε C B : ℝ) (k : ℕ) (P : α → Prop)
    (D : Fin m × α → Prop) : Prop :=
  let d := unitaryMarkSlice V D
  let u := unitaryMarkSlice V (fun i ↦ ¬ D i)
  let A := unitaryActive k P D
  let a := unitaryMarkSlice u A
  let b := unitaryMarkSlice u (fun i ↦ ¬ A i)
  UnitaryDeletedBounds q I d c X ε ∧
  (∀ x : UnitaryMarkChoice d,
    let Y := unitaryDivScale q (unitaryMarkDivisor q d x) X
    UnitaryMargins ℓ (ζ / 2) (exp L) Y ∧
    ∀ z ∈ unitaryMarkBlocks a, ∀ M ∈ unitaryEnlarged q a.label z Y,
      (unitaryTupleNorm q M : ℝ) ≤ 2 ^ Fintype.card ι * unitaryVolume X) ∧
  (∀ z ∈ unitaryMarkBlocks a,
    ∑ y ∈ unitaryBlockChoices a z, unitaryBlockProbability a z y = 1) ∧
  (0 ≤ unitaryDeletionOuter q d X a b (fun _ _ _ ↦ 1) ∧
    unitaryDeletionOuter q d X a b (fun _ _ _ ↦ 1) ≤ C) ∧
  ∀ F : UnitaryMarkChoice d → UnitaryMarkChoice a → UnitaryTuple q → ℝ,
    (∀ x y M, 0 ≤ F x y M) →
    unitaryMarkedMeasure q I V c X (fun z ↦ unitaryHitTest q d (fun i ↦ z i.val)
      (unitaryHitTest q a (fun i ↦ z i.val.val)
        (F (fun i ↦ z i.val) (fun i ↦ z i.val.val)))) ≤
      (1 + ε) * B * unitaryDeletionAverage q d X a b F

variable {a₀ b₀ : ι → ℝ}
    (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i))
    (hp : ∀ i, 2 ≤ Module.finrank ℚ (K i) → 0 < fullZetaResidue (K i))
    (hi : ∀ i, UnitaryInterval (I i) (a₀ i) (b₀ i))

omit [Fintype κ] in
include hs h hp hi in
/-- A single threshold works for every number of rounds and every choice
of the deleted and active indices, since only the active cardinality
enters the enlarged-box domination constant. -/
theorem unitary_mark_transition_uniform (hz : 0 < ζ) :
    ∃ C₀ B : ℝ, 0 < C₀ ∧ 0 < B ∧ ∀ᶠ L in atTop, ∀ (m N : ℕ)
      (V : UnitaryMarkWindows K S (Fin m × α))
      (ε C : ℝ), 0 < ε → UnitaryRoundBounds q I ℓ N ζ V L ε C →
      ∀ (c : UnitaryLabels q) (X : ι → ℝ), UnitaryMargins ℓ ζ (exp L) X →
      ∀ (k : ℕ) (P : α → Prop) (D : Fin m × α → Prop),
        UnitaryTransitionBounds q I c X V ℓ ζ L ε C₀ B k P D := by
  obtain ⟨B, hB, hb⟩ := unitary_unused_domination q I hs h hp hi (Fintype.card α)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hb
  obtain ⟨C₀, hC₀, hc⟩ := unitary_unused_mass q hs h
  have htop : Tendsto (fun L ↦ exp L ^ (ζ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hz)).comp tendsto_exp_atTop
  refine ⟨C₀, B, hC₀, hB, ?_⟩
  filter_upwards [Filter.eventually_all.mpr fun i ↦
    htop.eventually (eventually_ge_atTop (T i))] with L hL
  intro m N V ε C hε hv c X hx k P D
  let d := unitaryMarkSlice V D
  let u := unitaryMarkSlice V (fun i ↦ ¬ D i)
  let A := unitaryActive k P D
  let a := unitaryMarkSlice u A
  let b := unitaryMarkSlice u (fun i ↦ ¬ A i)
  obtain ⟨hd, hy, _⟩ := (hv.2.2 c X hx).2.2.2 D
  have hX (i : ι) := (rpow_pos_of_pos (exp_pos L) ζ).trans_le (hx.1 i).1
  have hn (i : Fin m × α) := (hv.1 i).1
  refine ⟨hd, fun x ↦ ⟨hy x, fun z hz' M hM ↦
    unitary_deletion_residual_norm q d X a x z hz' M hM hX⟩,
    fun _ hz' ↦ unitary_block_probability_sum a hz', ?_, ?_⟩
  · exact unitary_deletion_outer_mass q d X a b (fun i ↦ hn i.val) fun x ↦
      ⟨unitary_unused_measure_nonneg q a b _ (fun i ↦
        (rpow_pos_of_pos (exp_pos L) _).trans_le ((hy x).1 i).1) _ (fun _ _ ↦ zero_le_one),
       hc a b _ (fun i ↦ (rpow_pos_of_pos (exp_pos L) _).trans_le ((hy x).1 i).1)
        (fun i ↦ hn i.val.val) (fun i ↦ hn i.val.val)⟩
  · refine unitary_deletion_domination q I V c X hs _ A hε hd fun x ↦ ?_
    exact hT _ (fun i ↦ (hL i).trans ((hy x).1 i).1) _ _ _ a b
      (unitary_mark_slice_disjoint u A) (unitary_active_card k P D)

end Rounds


section Grid

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {N : ℕ} {block : α → ℕ} (g : UnitaryFixed E S N block)
    {m : ℕ} (V : UnitaryMarkWindows K S (Fin m × α))

/-- The tail uses an empty sum if the first index is at or beyond m. -/
noncomputable def unitaryMarkTail (x : UnitaryMarkChoice V) (k d : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico (k + d) m, ∑ i,
    log (if hj : j < m then ((x (⟨j, hj⟩, i)).val : ℝ) else 1)

theorem unitary_mark_tail_empty (x : UnitaryMarkChoice V) {k d : ℕ} (hk : m ≤ k + d) :
    unitaryMarkTail V x k d = 0 := by
  rw [unitaryMarkTail, Finset.Ico_eq_empty_of_le hk, Finset.sum_empty]

/-- The cost of restoring any part of round k+h is bounded by the
whole logarithmic tail. The marked rounds end at m-1. -/
theorem unitary_mark_tail {d : ℕ}
    (hd : 1 + unitaryScaleBeta N / 2 < 0.9 * (1 + unitaryScaleBeta N / 2)^d)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s : ℝ in atTop, ∀ (m : ℕ) (L : ℝ), 0 < L →
      ∀ V : UnitaryMarkWindows K S (Fin m × α),
        V.window = (fun i ↦ unitaryFixedSlot g L
          (s * (1 + unitaryScaleBeta N / 2)^i.1.val) i.2) →
        ∀ (x : UnitaryMarkChoice V) (k : ℕ),
          let T := unitaryMarkTail V x k d
          T ≤ 2 * (Fintype.card α : ℝ) * L *
            exp (-(0.9 * (1 + unitaryScaleBeta N / 2)^d *
              (s * (1 + unitaryScaleBeta N / 2)^k))) ∧
          T < ε * (L * exp (-(s * (1 + unitaryScaleBeta N / 2)^(k + 1)))) := by
  have hr : 1 < 1 + unitaryScaleBeta N / 2 :=
    lt_add_of_pos_right _ (half_pos (unitary_beta_range N).1)
  let P := unitarySplit E \ (S : Set ℕ)
  filter_upwards [unitary_deletion_bound hr d P g.a g.b g.lower,
    unitary_deletion_small hr hd he P g.a g.b g.lower] with s hb hs'
  intro m L hL V hv x k
  let p := fun (j : ℕ) (i : α) ↦ if hj : j < m then (x (⟨j, hj⟩, i)).val else 1
  have hp' (j : ℕ) (hj : j < m) (i : α) :
      p j i ∈ unitarySlot P L (g.a i) (g.b i) (s * (1 + unitaryScaleBeta N / 2)^j) := by
    rw [show p j i = (x (⟨j, hj⟩, i)).val by simp [p, hj]]
    change _ ∈ unitaryFixedSlot g L (s * (1 + unitaryScaleBeta N / 2)^j) i
    rw [← congrFun hv (⟨j, hj⟩, i)]
    exact (x (⟨j, hj⟩, i)).property
  simpa only [unitaryMarkTail, p, apply_dite Nat.cast, Nat.cast_one] using
    And.intro (hb m k L hL p hp') (hs' m k L hL p hp')

/-- The exact final scale and the lower bound on every next scale. -/
theorem unitary_mark_depth_scales {s L : ℝ} (hL : 1 < L) (hs' : 0 < s)
    (hf : s * (1 + unitaryScaleBeta N / 2)^m = (1 - unitaryScaleBeta N) * log L) :
    let d := fun k : ℕ ↦ L * exp (-(s * (1 + unitaryScaleBeta N / 2)^k))
    d m = L ^ unitaryScaleBeta N ∧ ∀ k ≤ m, L ^ unitaryScaleBeta N ≤ d k := by
  intro d
  have he : d m = L ^ unitaryScaleBeta N := by
    dsimp only [d]
    rw [hf, rpow_def_of_pos (zero_lt_one.trans hL), ← exp_log (zero_lt_one.trans hL),
      log_exp, ← exp_add]
    congr 1
    ring
  refine ⟨he, fun k hk ↦ ?_⟩
  rw [← he]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
    ((unitary_grid_admissible (unitary_beta_range N).1 hL hs' hf k hk).2.trans_eq hf.symm)))
    (zero_lt_one.trans hL).le


/-- The numerical inputs for the whole descent, with one common grid.
The sum of comparison errors tends to zero for this same grid. -/
def UnitaryDeletionGrid (d : ℕ) (s L ε : ℝ) : Prop :=
  let r := 1 + unitaryScaleBeta N / 2
  let depth := fun k : ℕ ↦ L * exp (-(s * r ^ k))
  depth m = L ^ unitaryScaleBeta N ∧
  (∀ k ≤ m, L ^ unitaryScaleBeta N ≤ depth k) ∧
  (Finset.univ.filter fun i : Fin m × α ↦ i.1.val < d).powerset.card ≤
    2 ^ (d * Fintype.card α) ∧
  ∀ (x : UnitaryMarkChoice V) (k : ℕ), k < m →
    (unitaryIntervening (m := m) (α := α) k d).powerset.card ≤
      2 ^ ((d - 1) * Fintype.card α) ∧
    unitaryMarkTail V x k d ≤ 2 * (Fintype.card α : ℝ) * L *
      exp (-(0.9 * r ^ d * (s * r ^ k))) ∧
    unitaryMarkTail V x k d < ε * depth (k + 1)

variable {κ : Type} [Fintype κ] (ℓ : κ → (ι → ℝ) →L[ℝ] ℝ)
    {a₀ b₀ : ι → ℝ} {ζ : ℝ}
    (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i))
    (hp : ∀ i, 2 ≤ Module.finrank ℚ (K i) → 0 < fullZetaResidue (K i))
    (hi : ∀ i, UnitaryInterval (I i) (a₀ i) (b₀ i))

include hs h hp hi in
/-- One grid and one set of constants serve every transition. The
supplied slot predicate selects the active factor. No depth hypothesis
enters the arithmetic estimates. -/
theorem unitary_mark_deletion_limits (hz : 0 < ζ)
    {u : ℝ → ℝ} (hu : Tendsto u atTop atTop) (ho : u =o[atTop] log)
    {d : ℕ} (hd : 1 + unitaryScaleBeta N / 2 < 0.9 * (1 + unitaryScaleBeta N / 2)^d) :
    ∃ (m : ℝ → ℕ) (s : ℝ → ℝ) (C C₀ B : ℝ),
      0 < C ∧ 0 < C₀ ∧ 0 < B ∧ Tendsto s atTop atTop ∧
      Tendsto (fun L : ℝ ↦ (m L : ℝ) * (L ^ (-(1/2:ℝ)) + L ^ (-unitaryScaleBeta N)) +
        ∑ k ∈ Finset.range (m L), exp (-3 * (unitaryScaleBeta N / 2) *
          (s L * (1 + unitaryScaleBeta N / 2)^k))) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop,
        0 < s L ∧ s L * (1 + unitaryScaleBeta N / 2)^(m L) = (1 - unitaryScaleBeta N) * log L ∧
        ∀ V : UnitaryMarkWindows K S (Fin (m L) × α),
          V.window = (fun i ↦ unitaryFixedSlot g L
            (s L * (1 + unitaryScaleBeta N / 2)^i.1.val) i.2) →
          UnitaryRoundBounds q I ℓ N ζ V L ε C ∧
          UnitaryDeletionGrid (N := N) V d (s L) L ε ∧
          (∀ (x : UnitaryMarkChoice V) (k : Fin (m L)), ∃ R,
            UnitaryListScales g L (s L * (1 + unitaryScaleBeta N / 2)^k.val) R ∧
            ∀ i, (x (k,i)).val ∈ unitaryWindow (unitarySplit E \ (S : Set ℕ)) (R i) (2 * R i)) ∧
          ∀ (c : UnitaryLabels q) (X : ι → ℝ), UnitaryMargins ℓ ζ (exp L) X →
            ∀ (k : ℕ), k < m L → ∀ (P : α → Prop) (D : Finset (Fin (m L) × α)),
              D ⊆ unitaryIntervening k d →
                UnitaryTransitionBounds q I c X V ℓ ζ L ε C₀ B k P (fun i ↦ i ∈ D) := by
  obtain ⟨m, s, C, hc, ht, hg⟩ := unitary_mark_round_limits q I hs h hp hi ℓ g hz hu ho hd
  obtain ⟨C₀, B, hC₀, hB, hb⟩ := unitary_mark_transition_uniform (α := α) q I hs ℓ h hp hi hz
  have hr : 1 < 1 + unitaryScaleBeta N / 2 :=
    lt_add_of_pos_right _ (half_pos (unitary_beta_range N).1)
  have hm : ∀ᶠ L in atTop, (m L : ℝ) ≤ log (log L) / log (1 + unitaryScaleBeta N / 2) := by
    filter_upwards [hg 1 zero_lt_one, ht.eventually (eventually_ge_atTop 1),
      eventually_gt_atTop (1 : ℝ)] with L hL hs' hL'
    rw [le_div_iff₀ (log_pos hr), ← log_pow]
    apply log_le_log (pow_pos (zero_lt_one.trans hr) _)
    exact (le_mul_of_one_le_left (pow_nonneg (zero_lt_one.trans hr).le _) hs').trans
      (hL.2.1.trans_le (mul_le_of_le_one_left (log_pos hL').le
        (sub_le_self _ (unitary_beta_range N).1.le)))
  refine ⟨m, s, C, C₀, B, hc, hC₀, hB, ht,
    unitary_round_error (unitary_beta_range N).1 ht m hm, fun ε he ↦ ?_⟩
  filter_upwards [hg ε he, hb, ht.eventually (unitary_mark_tail (K := K) g hd he),
    eventually_gt_atTop (1 : ℝ)] with L hL hbound htail hL'
  refine ⟨hL.1, hL.2.1, fun V hv ↦ ?_⟩
  obtain ⟨hw, hlist⟩ := hL.2.2.2 V hv
  obtain ⟨hf, hlo⟩ := unitary_mark_depth_scales hL' hL.1 hL.2.1
  refine ⟨hw, ⟨hf, hlo, unitary_initial_deletion_count d, fun x k _ ↦
    ⟨unitary_deletion_count k d, htail (m L) L (zero_lt_one.trans hL') V hv x k⟩⟩,
    hlist, fun c X hx k _ P D _ ↦ hbound (m L) N V ε C he hw c X hx k P (fun i ↦ i ∈ D)⟩

end Grid

end Manin
