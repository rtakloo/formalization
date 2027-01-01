import Manin.UnitaryMarkMomentLimits
import Manin.UnitaryMesh
import Manin.UnitaryStrips

/-! Lemma 19.2(1) and §34. A fixed relative subdivision changes only
the scales of the squarefree background boxes. The probability of each
prime list, its translated classes and the collision test are exact. -/

namespace Manin

open NumberField Filter Topology
open scoped Classical nonZeroDivisors symmDiff

/-- The cells partition `[1,2)` with the endpoint convention of
`unitaryWindow`. They are fixed independently of the dyadic block. -/
structure UnitaryMarkMesh (κ : Type) [Fintype κ] (δ : ℝ) where
  left : κ → ℝ
  right : κ → ℝ
  lower : ∀ j, 1 ≤ left j
  strict : ∀ j, left j < right j
  upper : ∀ j, right j ≤ 2
  width : ∀ j, right j - left j ≤ δ
  cover : ∀ t : ℝ, 1 ≤ t → t < 2 → ∃! j, left j ≤ t ∧ t < right j

variable {ι α κ : Type} [Fintype ι] [Fintype α] [Fintype κ] {K : ι → Type}
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] {S : Finset ℕ} {δ : ℝ}

/-- A fixed partition exists for every positive mesh bound. -/
theorem unitary_mark_mesh_exists (hd : 0 < δ) :
    ∃ n : ℕ, Nonempty (UnitaryMarkMesh (Fin n) δ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn' : 0 < (n : ℝ) := (div_pos one_pos hd).trans hn
  have hw : 1 / (n : ℝ) ≤ δ := by
    rw [div_le_iff₀ hn', mul_comm]
    exact ((div_lt_iff₀ hd).mp hn).le
  refine ⟨n, ⟨⟨fun j ↦ 1 + j.val / (n : ℝ), fun j ↦ 1 + (j.val + 1 : ℝ) / n,
    fun j ↦ le_add_of_nonneg_right (by positivity), ?_, ?_, ?_, ?_⟩⟩⟩
  · intro j
    exact add_lt_add_left (div_lt_div_of_pos_right (lt_add_one _) hn') _
  · intro j
    have hj : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    linarith [(div_le_one hn').mpr hj]
  · intro j
    rw [add_sub_add_left_eq_sub, ← sub_div, add_sub_cancel_left]
    exact hw
  · intro t ht ht'
    let u := (t - 1) * n
    have hu : 0 ≤ u := mul_nonneg (sub_nonneg.mpr ht) hn'.le
    have hu' : u < n := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right (show t - 1 < 1 by linarith) hn'
    have h₀ := Nat.floor_le hu
    have h₁ := Nat.lt_floor_add_one u
    have hj : ⌊u⌋₊ < n := Nat.cast_lt (α := ℝ) |>.mp (h₀.trans_lt hu')
    refine ⟨⟨⌊u⌋₊, hj⟩, ⟨?_, ?_⟩, ?_⟩
    · dsimp only
      rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hn']
      exact h₀
    · dsimp only
      rw [add_comm, ← sub_lt_iff_lt_add, lt_div_iff₀ hn']
      exact h₁
    · intro k hk
      apply Fin.ext
      have h₂ : (k.val : ℝ) ≤ u := (div_le_iff₀ hn').mp (by linarith [hk.1])
      have h₃ : u < (k.val : ℝ) + 1 := (lt_div_iff₀ hn').mp (by linarith [hk.2])
      have h₄ : k.val < ⌊u⌋₊ + 1 := by exact_mod_cast h₂.trans_lt h₁
      have h₅ : ⌊u⌋₊ < k.val + 1 := by exact_mod_cast h₀.trans_lt h₃
      exact Nat.le_antisymm (Nat.le_of_lt_succ h₄) (Nat.le_of_lt_succ h₅)

variable (w : UnitaryMarkWindows K S α) (m : UnitaryMarkMesh κ δ)

/-- The selection depends only on one prime and its window. -/
structure UnitaryMarkCells where
  base : ∀ a, ↥(w.window a) → ℝ
  cell : ∀ a, ↥(w.window a) → κ
  dyadic : ∀ a p, ∃ n : ℕ, base a p = (2 : ℝ) ^ n
  mem : ∀ a p, m.left (cell a p) * base a p ≤ (p.val : ℝ) ∧
    (p.val : ℝ) < m.right (cell a p) * base a p

noncomputable def unitaryMarkLeft (r : UnitaryMarkCells w m) (a : α)
    (p : ↥(w.window a)) : ℝ :=
  m.left (r.cell a p) * r.base a p

omit [Fintype α] in
theorem unitary_mark_cell_bounds (r : UnitaryMarkCells w m) (a : α) (p : ↥(w.window a)) :
    0 < unitaryMarkLeft w m r a p ∧ unitaryMarkLeft w m r a p ≤ (p.val : ℝ) ∧
      (p.val : ℝ) ≤ (1 + δ) * unitaryMarkLeft w m r a p := by
  let j := r.cell a p
  have hQ : 0 < r.base a p := by
    obtain ⟨n, hn⟩ := r.dyadic a p
    rw [hn]
    positivity
  have hj := m.lower j
  have hd : 0 ≤ δ := (sub_pos.mpr (m.strict j)).le.trans (m.width j)
  refine ⟨mul_pos (zero_lt_one.trans_le hj) hQ, (r.mem a p).1, ?_⟩
  rw [unitaryMarkLeft, ← mul_assoc]
  refine (r.mem a p).2.le.trans (mul_le_mul_of_nonneg_right ?_ hQ.le)
  exact show m.right j ≤ (1 + δ) * m.left j by
    nlinarith [m.width j, mul_nonneg hd (sub_nonneg.mpr hj)]

variable {τ : Type} [Fintype τ] {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {N : ℕ} {block : τ → ℕ}

omit [Fintype α] in
/-- In the actual slots the full eligible cell lies in the same window.
The contact bounds of `unitary_mesh_contact` apply before restriction. -/
theorem unitary_mark_mesh_slots (g : UnitaryFixed E S N block) (L : ℝ)
    (slot : α → τ) (s : α → ℝ)
    (hw : ∀ a, w.window a = unitaryFixedSlot g L (s a) (slot a)) :
    ∃ r : UnitaryMarkCells w m, ∀ a p,
      UnitaryMeshBlock g L (s a) (slot a) (r.base a p) ∧
      p.val ∈ unitaryWindow (unitarySplit E \ (S : Set ℕ))
        (unitaryMarkLeft w m r a p) (m.right (r.cell a p) * r.base a p) ∧
      unitaryWindow (unitarySplit E \ (S : Set ℕ))
        (unitaryMarkLeft w m r a p) (m.right (r.cell a p) * r.base a p) ⊆ w.window a := by
  have hp (a : α) (p : ↥(w.window a)) : p.val ∈ unitaryFixedSlot g L (s a) (slot a) :=
    by rw [← hw]; exact p.property
  choose Q hQ hP using fun a p ↦ unitary_mesh_block (hp a p)
  have hc (a : α) (p : ↥(w.window a)) :
      ∃ j, m.left j * Q a p ≤ (p.val : ℝ) ∧ (p.val : ℝ) < m.right j * Q a p := by
    have hpos : 0 < Q a p := (Real.exp_pos _).trans_le (hQ a p).2.1
    obtain ⟨_, _, hlo, hhi⟩ := unitary_mem_window.mp (hP a p)
    obtain ⟨j, hj, _⟩ := m.cover ((p.val : ℝ) / Q a p)
      ((le_div_iff₀ hpos).mpr (by simpa only [one_mul] using hlo)) ((div_lt_iff₀ hpos).mpr hhi)
    exact ⟨j, (le_div_iff₀ hpos).mp hj.1, (div_lt_iff₀ hpos).mp hj.2⟩
  choose j hj using hc
  refine ⟨⟨Q, j, fun a p ↦ (hQ a p).1, hj⟩, fun a p ↦ ⟨hQ a p, ?_, ?_⟩⟩
  · obtain ⟨hn, he, _⟩ := unitary_mem_window.mp (hP a p)
    exact unitary_mem_window.mpr ⟨hn, he, hj a p⟩
  · rw [hw]
    exact unitary_mesh_subset (hQ a p) (m.lower _) (m.upper _)

variable (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)
    (A : UnitaryTuple q) (c : UnitaryLabels q) (X : ι → ℝ)

/-- The scale after the earlier exact divisions and the current cell divisions. -/
noncomputable def unitaryMarkMeshScale (r : UnitaryMarkCells w m) (x : UnitaryMarkChoice w) :
    ι → ℝ :=
  unitaryEndpointScale w.label (fun a ↦ unitaryMarkLeft w m r a (x a)) (unitaryDivScale q A X)

noncomputable def unitaryMarkMeshDivided (r : UnitaryMarkCells w m)
    (F : UnitaryMarkChoice w → UnitaryTuple q → ℝ) (x : UnitaryMarkChoice w) : ℝ :=
  unitaryMarkAverage q I (unitaryDivClass q (unitaryMarkDivisor q w x) (unitaryDivClass q A c))
    (unitaryMarkMeshScale w m q A X r x) (unitaryMarkTest q w x (F x))

noncomputable def unitaryMarkMeshLaw (r : UnitaryMarkCells w m)
    (F : UnitaryMarkChoice w → UnitaryTuple q → ℝ) : ℝ :=
  ∑ x : UnitaryMarkChoice w, unitaryMarkProbability w x * unitaryMarkMeshDivided w m q I A c X r F x

/-- Reinsertion uses the actual prime ideals. The prior test also detects
collisions involving the earlier divisors. -/
theorem unitary_mark_mesh_reinsert (hs : ∀ i, UnitaryRaySupport (q i) S)
    (r : UnitaryMarkCells w m) (F : UnitaryMarkChoice w → UnitaryTuple q → ℝ)
    (x : UnitaryMarkChoice w) :
    unitaryMarkMeshDivided w m q I A c X r (fun y ↦ unitaryMarkPriorTest q A (F y)) x =
      unitaryMarkAverage q I (unitaryDivClass q (unitaryMarkDivisor q w x) (unitaryDivClass q A c))
        (unitaryMarkMeshScale w m q A X r x)
        (unitaryMarkPriorTest q (unitaryTimes q A (unitaryMarkDivisor q w x)) (F x)) := by
  unfold unitaryMarkMeshDivided
  congr 1
  exact funext (unitary_mark_prior_test q w A hs x (F x))

/-- All primes in the same cells have the same background scales. -/
theorem unitary_mark_mesh_scale_eq (r : UnitaryMarkCells w m) (x y : UnitaryMarkChoice w)
    (he : ∀ a, r.base a (x a) = r.base a (y a) ∧ r.cell a (x a) = r.cell a (y a)) :
    unitaryMarkMeshScale w m q A X r x = unitaryMarkMeshScale w m q A X r y := by
  unfold unitaryMarkMeshScale
  apply congrArg (fun u ↦ unitaryEndpointScale w.label u (unitaryDivScale q A X))
  funext a
  simp only [unitaryMarkLeft, (he a).1, (he a).2]

variable (hs : ∀ i, UnitaryRaySupport (q i) S)

include hs in
/-- Even with repeated labels, the total factor is at most `(1+δ)^h`. -/
theorem unitary_mark_mesh_scale (r : UnitaryMarkCells w m) (x : UnitaryMarkChoice w)
    (hd : 0 ≤ δ) (hx : ∀ i, 0 < unitaryDivScale q (unitaryMarkDivisor q w x)
      (unitaryDivScale q A X) i) :
    let Y := unitaryDivScale q (unitaryMarkDivisor q w x) (unitaryDivScale q A X)
    Y ≤ unitaryMarkMeshScale w m q A X r x ∧
    ∀ i, unitaryMarkMeshScale w m q A X r x i ≤ (1 + δ) ^ Fintype.card α * Y i := by
  dsimp only [unitaryMarkMeshScale, unitaryMarkDivisor]
  rw [unitary_mark_scale q hs]
  unfold unitaryMarkDivisor at hx
  rw [unitary_mark_scale q hs] at hx
  have hb := fun a ↦ unitary_mark_cell_bounds w m r a (x a)
  have hl (i : ι) : 0 < ∏ a, if w.label a = i then unitaryMarkLeft w m r a (x a) else 1 := by
    refine Finset.prod_pos fun a _ ↦ ?_
    split
    · exact (hb a).1
    · exact one_pos
  have hp (i : ι) : 0 < ∏ a, if w.label a = i then ((x a).val : ℝ) else 1 := by
    refine Finset.prod_pos fun a _ ↦ ?_
    split
    · exact (hb a).1.trans_le (hb a).2.1
    · exact one_pos
  have hX (i : ι) : 0 < unitaryDivScale q A X i :=
    (div_pos_iff_of_pos_right (hp i)).mp (hx i)
  constructor
  · intro i
    refine div_le_div_of_nonneg_left (hX i).le (hl i) (Finset.prod_le_prod (fun a _ ↦ ?_)
      (fun a _ ↦ ?_))
    · split
      · exact (hb a).1.le
      · exact zero_le_one
    · split
      · exact (hb a).2.1
      · exact le_rfl
  · intro i
    have hh : (∏ a, if w.label a = i then ((x a).val : ℝ) else 1) ≤
        (1 + δ) ^ Fintype.card α * ∏ a, if w.label a = i then unitaryMarkLeft w m r a (x a)
          else 1 := by
      rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod (fun a _ ↦ ?_) fun a _ ↦ ?_
      · split
        · exact Nat.cast_nonneg _
        · exact zero_le_one
      · split
        · exact (hb a).2.2
        · simpa using hd
    unfold unitaryEndpointScale
    rw [← mul_div_assoc, div_le_div_iff₀ (hl i) (hp i), mul_comm _ (unitaryDivScale q A X i),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (hX i).le

private theorem mesh_power (n : ℕ) (hd : 0 ≤ δ) (hu : δ ≤ 1) :
    (1 + δ) ^ n ≤ 1 + 2 ^ n * δ := by
  have h : (1 + δ) ^ n ≤ 1 + (2 ^ n - 1) * δ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      apply (mul_le_mul_of_nonneg_right ih (by positivity)).trans
      have h₂ : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have h₃ := mul_le_mul_of_nonneg_right hu (mul_nonneg (sub_nonneg.mpr h₂) hd)
      linarith only [h₃]
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hd) _)

variable {a b : ι → ℝ}
    (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i))
    (hp : ∀ i, 2 ≤ Module.finrank ℚ (K i) → 0 < fullZetaResidue (K i))
    (hi : ∀ i, UnitaryInterval (I i) (a i) (b i))

include h hp hi hs in
/-- Uniform relative symmetric-difference mass. The threshold is independent
of the mesh width, the classes and the choice of the larger scales. -/
theorem unitary_mark_mesh_strip (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ T : ι → ℝ,
      ∀ (c : UnitaryLabels q) (Y Z : ι → ℝ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
        T ≤ Y → Y ≤ Z → (∀ i, Z i ≤ (1 + δ) ^ n * Y i) →
        0 < unitaryPopulation q I (unitaryFree q) c Y ∧
        0 < unitaryPopulation q I (unitaryFree q) c Z ∧
        ((((unitaryBoxes q I c Y).filter (unitaryFree q) ∆
          (unitaryBoxes q I c Z).filter (unitaryFree q)).card : ℝ) /
          unitaryPopulation q I (unitaryFree q) c Y) ≤ C * δ + ε := by
  obtain ⟨R, hR, hr⟩ := unitary_strip_relative q I h hp hi hs
  obtain ⟨B, hB, hb⟩ := unitary_boxes_bound q I h
  let D := unitaryScalar q a b S / 2
  have hD : 0 < D := half_pos (unitary_scalar_pos q I hp hi S)
  let M := (1 + (2 ^ n : ℝ) ^ Fintype.card ι) * B / D
  have hM : 0 < M := by unfold M; positivity
  refine ⟨(R + M) * 2 ^ n, by positivity, fun ε hε ↦ ?_⟩
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((hr ε hε).and
    ((unitary_scalar_lower q I h hp hi hs).and (eventually_ge_atTop (fun _ : ι ↦ (1 : ℝ)))))
  refine ⟨T, fun c Y Z δ hd hu ht hy hz ↦ ?_⟩
  have pos (U : ι → ℝ) (hU : T ≤ U) (i : ι) := zero_lt_one.trans_le ((hT U hU).2.2 i)
  have lower (U : ι → ℝ) (hU : T ≤ U) : D * unitaryVolume U <
      unitaryPopulation q I (unitaryFree q) c U := (hT U hU).2.1 c
  have hv := unitary_volume_pos (pos Y ht)
  have hpop := (mul_pos hD hv).trans (lower Y ht)
  have ht' := ht.trans hy
  refine ⟨hpop, (mul_pos hD (unitary_volume_pos (pos Z ht'))).trans (lower Z ht'), ?_⟩
  rw [mul_assoc]
  by_cases hsml : 2 ^ n * δ ≤ 1
  · refine ((hT Y ht).1 c _ Z (by positivity) hsml hy fun i ↦
      (hz i).trans (mul_le_mul_of_nonneg_right (mesh_power n hd hu) (pos Y ht i).le)).trans ?_
    exact add_le_add_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM.le)
      (by positivity)) _
  have hvol : unitaryVolume Z ≤ (2 ^ n : ℝ) ^ Fintype.card ι * unitaryVolume Y := by
    unfold unitaryVolume
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun i _ ↦ (pos Z ht' i).le) fun i _ ↦ (hz i).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) n)
      (pos Y ht i).le
  apply le_trans (b := M)
  · rw [div_le_iff₀ hpop]
    apply le_trans _ (mul_le_mul_of_nonneg_left (lower Y ht).le hM.le)
    have he : M * D = (1 + (2 ^ n : ℝ) ^ Fintype.card ι) * B := div_mul_cancel₀ _ hD.ne'
    rw [← mul_assoc, he]
    have bound (U : ι → ℝ) (hU : T ≤ U) :
        (((unitaryBoxes q I c U).filter (unitaryFree q)).card : ℝ) ≤ B * unitaryVolume U :=
      (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (hb c U (pos U hU))
    rw [symmDiff, Finset.sup_eq_union]
    apply (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans
    rw [Nat.cast_add]
    have h₁ := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card (Finset.sdiff_subset
      (s := (unitaryBoxes q I c Y).filter (unitaryFree q))
      (t := (unitaryBoxes q I c Z).filter (unitaryFree q))))
    have h₂ := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card (Finset.sdiff_subset
      (s := (unitaryBoxes q I c Z).filter (unitaryFree q))
      (t := (unitaryBoxes q I c Y).filter (unitaryFree q))))
    linarith only [h₁, h₂, bound Y ht, bound Z ht', mul_le_mul_of_nonneg_left hvol hB.le]
  · exact (le_add_of_nonneg_left hR.le).trans
      ((le_mul_of_one_le_right (add_nonneg hR.le hM.le) (le_of_not_ge hsml)).trans
        (le_add_of_nonneg_right hε.le))

private theorem mesh_average {Ω : Type} [DecidableEq Ω] (s t : Finset Ω)
    (f : Ω → ℝ) (hf : ∀ x, |f x| ≤ 1) (hs : 0 < (s.card : ℝ)) (ht : 0 < (t.card : ℝ)) :
    |(∑ x ∈ s, f x) / s.card - (∑ x ∈ t, f x) / t.card| ≤
      2 * (((s ∆ t).card : ℝ) / s.card) := by
  have bound (u : Finset Ω) : |∑ x ∈ u, f x| ≤ (u.card : ℝ) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
      (Finset.abs_sum_le_sum_abs f u).trans (Finset.sum_le_sum fun x _ ↦ hf x)
  have hsum (f : Ω → ℝ) (hf : ∀ x, |f x| ≤ 1) :
      |(∑ x ∈ s, f x) - ∑ x ∈ t, f x| ≤ ((s ∆ t).card : ℝ) := by
    have bound (u : Finset Ω) : |∑ x ∈ u, f x| ≤ (u.card : ℝ) := by
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
        (Finset.abs_sum_le_sum_abs f u).trans (Finset.sum_le_sum fun x _ ↦ hf x)
    have he : (∑ x ∈ s, f x) - ∑ x ∈ t, f x =
        (∑ x ∈ s \ t, f x) - ∑ x ∈ t \ s, f x := by
      rw [← Finset.sdiff_inter_self_left s t, ← Finset.sdiff_inter_self_right t s,
        Finset.sum_sdiff_eq_sub Finset.inter_subset_left,
        Finset.sum_sdiff_eq_sub Finset.inter_subset_right]
      ring
    rw [he]
    have hd : Disjoint (s \ t) (t \ s) := by
      rw [Finset.disjoint_left]
      exact fun _ ha hb ↦ (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
    rw [symmDiff, Finset.sup_eq_union]
    rw [Finset.card_union_of_disjoint hd, Nat.cast_add]
    exact (abs_sub _ _).trans (add_le_add (bound _) (bound _))
  have hc : |(s.card : ℝ) - t.card| ≤ ((s ∆ t).card : ℝ) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
      hsum (fun _ ↦ 1) (fun _ ↦ by simp)
  let u := (∑ x ∈ t, f x) / t.card
  have hu : |u| ≤ 1 := by
    dsimp only [u]
    rw [abs_div, abs_of_pos ht]
    exact div_le_one_of_le₀ (bound t) ht.le
  have he : (∑ x ∈ s, f x) / s.card - u =
      ((∑ x ∈ s, f x) - (∑ x ∈ t, f x) - ((s.card : ℝ) - t.card) * u) / s.card := by
    dsimp only [u]
    field_simp
    ring
  rw [he, abs_div, abs_of_pos hs, two_mul, ← add_div]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hsum f hf) ?_)) hs.le
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans hc

include h hp hi hs in
/-- One threshold for every prime list, class and bounded test, including
tests depending on the primes. The symmetric difference is measured relative
to the full exact divided population. -/
theorem unitary_mark_mesh_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ T : ι → ℝ,
      ∀ (w : UnitaryMarkWindows K S α) (δ : ℝ) (m : UnitaryMarkMesh κ δ)
        (r : UnitaryMarkCells w m) (A : UnitaryTuple q) (c : UnitaryLabels q) (X : ι → ℝ),
        0 ≤ δ → δ ≤ 1 → ∀ x : UnitaryMarkChoice w,
        let D := unitaryMarkDivisor q w x
        let d := unitaryDivClass q D (unitaryDivClass q A c)
        let Y := unitaryDivScale q D (unitaryDivScale q A X)
        let Z := unitaryMarkMeshScale w m q A X r x
        T ≤ Y →
        ((((unitaryBoxes q I d Y).filter (unitaryFree q) ∆
          (unitaryBoxes q I d Z).filter (unitaryFree q)).card : ℝ) /
          unitaryPopulation q I (unitaryFree q) d Y) ≤ C * δ + ε ∧
        ∀ F : UnitaryMarkChoice w → UnitaryTuple q → ℝ, (∀ y J, |F y J| ≤ 1) →
          |unitaryMarkDivided q I w A c X F x - unitaryMarkMeshDivided w m q I A c X r F x| ≤
            2 * (C * δ + ε) := by
  obtain ⟨C, hC, hstrip⟩ := unitary_mark_mesh_strip q I hs h hp hi (Fintype.card α)
  refine ⟨C, hC, fun ε hε ↦ ?_⟩
  obtain ⟨T, hT⟩ := hstrip ε hε
  refine ⟨T ⊔ (fun _ ↦ 1), ?_⟩
  intro w δ m r A c X hd hu x D d Y Z ht
  have hY (i : ι) : 0 < Y i := zero_lt_one.trans_le ((le_sup_right.trans ht) i)
  obtain ⟨hy, hz⟩ := unitary_mark_mesh_scale w m q A X hs r x hd hY
  obtain ⟨h₁, h₂, h₃⟩ := hT d Y Z δ hd hu (le_sup_left.trans ht) hy hz
  refine ⟨h₃, fun F hF ↦ ?_⟩
  have hf (J : UnitaryTuple q) : |unitaryMarkTest q w x (F x) J| ≤ 1 := by
    unfold unitaryMarkTest
    split
    · exact hF _ _
    · simp
  exact (mesh_average _ _ _ hf h₁ h₂).trans (mul_le_mul_of_nonneg_left h₃ zero_le_two)

include h hp hi hs in
/-- The replacement costs the same error after averaging over the exact
prime probabilities, uniformly even when the windows vary. -/
theorem unitary_mark_mesh_law :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ T : ι → ℝ,
      ∀ (w : UnitaryMarkWindows K S α) (δ : ℝ) (m : UnitaryMarkMesh κ δ)
        (r : UnitaryMarkCells w m) (A : UnitaryTuple q) (c : UnitaryLabels q) (X : ι → ℝ),
        0 ≤ δ → δ ≤ 1 → (∀ a, (w.window a).Nonempty) →
        (∀ x : UnitaryMarkChoice w, T ≤ unitaryDivScale q (unitaryMarkDivisor q w x)
          (unitaryDivScale q A X)) →
        ∀ F : UnitaryMarkChoice w → UnitaryTuple q → ℝ, (∀ y J, |F y J| ≤ 1) →
          |unitaryMarkLaw q I w A c X F - unitaryMarkMeshLaw w m q I A c X r F| ≤ C * δ + ε := by
  obtain ⟨C, hC, hmesh⟩ := unitary_mark_mesh_uniform (α := α) (κ := κ) q I hs h hp hi
  refine ⟨2 * C, by positivity, fun ε hε ↦ ?_⟩
  obtain ⟨T, hT⟩ := hmesh (ε / 2) (half_pos hε)
  refine ⟨T, fun w δ m r A c X hd hu hw hx F hF ↦ ?_⟩
  rw [unitaryMarkLaw, unitaryMarkMeshLaw, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x : UnitaryMarkChoice w, unitaryMarkProbability w x * (2 * (C * δ + ε / 2)) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (unitary_mark_probability_nonneg w x)]
      exact mul_le_mul_of_nonneg_left ((hT w δ m r A c X hd hu x (hx x)).2 F hF)
        (unitary_mark_probability_nonneg w x)
    _ = _ := by rw [← Finset.sum_mul, unitary_mark_probability_sum w hw]; ring

include h hp hi hs in
/-- Compare the marked measure directly to the cell law, retaining the
prime-dependent tests and the exact count-ratio error of the prior box. -/
theorem unitary_mark_mesh_marked :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ T : ι → ℝ,
      ∀ (w : UnitaryMarkWindows K S α) (δ : ℝ) (m : UnitaryMarkMesh κ δ)
        (r : UnitaryMarkCells w m) (A : UnitaryTuple q) (c : UnitaryLabels q) (X : ι → ℝ),
        0 ≤ δ → δ ≤ 1 → (∀ a, (w.window a).Nonempty) →
        (∀ x : UnitaryMarkChoice w, T ≤ unitaryDivScale q (unitaryMarkDivisor q w x)
          (unitaryDivScale q A X)) →
        ∀ F : UnitaryMarkChoice w → UnitaryTuple q → ℝ, (∀ y J, |F y J| ≤ 1) →
          |unitaryMarkedMeasure q I w (unitaryDivClass q A c) (unitaryDivScale q A X) F -
            unitaryMarkMeshLaw w m q I A c X r F| ≤ C * δ + ε := by
  obtain ⟨C, hC, hl⟩ := unitary_mark_mesh_law (α := α) (κ := κ) q I hs h hp hi
  refine ⟨C, hC, fun ε hε ↦ ?_⟩
  obtain ⟨T, hT⟩ := hl (ε / 2) (half_pos hε)
  obtain ⟨U, hU⟩ := unitary_mark_fixed_uniform (α := α) q I hs h hp hi (half_pos hε)
  refine ⟨T ⊔ U, fun w δ m r A c X hd hu hw hx F hF ↦ ?_⟩
  refine (abs_sub_le _ (unitaryMarkLaw q I w A c X F) _).trans ?_
  have h₁ := (hU w A c X hw (fun x ↦ le_sup_right.trans (hx x))).1 F hF
  have h₂ := hT w δ m r A c X hd hu hw (fun x ↦ le_sup_left.trans (hx x)) F hF
  exact (add_le_add h₁ h₂).trans_eq (by ring)

include h hp hi hs in
/-- Fixed-window reinsertion with mesh scales. The prior divisor may vary.
The divergence and double-division conditions are those of the moment
theorem, and the bound is uniform in the class, mesh and bounded test. -/
theorem unitary_mark_mesh_limit {β : Type} {l : Filter β}
    (W : β → UnitaryMarkWindows K S α) (A : β → UnitaryTuple q) (Y : β → ι → ℝ)
    (hw : ∀ᶠ z in l, ∀ a, ((W z).window a).Nonempty)
    (hm : ∀ a, Tendsto (fun z ↦ unitaryMarkM (W z) a) l atTop)
    (hr : ∀ a, Tendsto (fun z ↦ (unitaryLeast ((W z).window a) : ℝ)) l atTop)
    (hx : ∀ T : ι → ℝ, ∀ᶠ z in l, ∀ x : UnitaryMarkChoice (W z),
      T ≤ unitaryDivScale q (unitaryMarkDivisor q (W z) x) (unitaryDivScale q (A z) (Y z)))
    (hy : ∀ T : ι → ℝ, ∀ᶠ z in l, ∀ x y : UnitaryMarkChoice (W z),
      T ≤ unitaryDivScale q (unitaryPrescription q (unitaryMarkPairPlaces (W z) x y))
        (unitaryDivScale q (A z) (Y z))) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ z in l, ∀ (c : UnitaryLabels q)
      (δ : ℝ) (m : UnitaryMarkMesh κ δ) (r : UnitaryMarkCells (W z) m),
      0 ≤ δ → δ ≤ 1 → ∀ F : UnitaryTuple q → ℝ, (∀ J, |F J| ≤ 1) →
        |unitaryMarkAverage q I (unitaryDivClass q (A z) c) (unitaryDivScale q (A z) (Y z)) F -
          unitaryMarkMeshLaw (W z) m q I (A z) c (Y z) r (fun _ ↦ F)| ≤ C * δ + ε := by
  obtain ⟨C, hC, hl⟩ := unitary_mark_mesh_law (α := α) (κ := κ) q I hs h hp hi
  refine ⟨C, hC, fun ε hε ↦ ?_⟩
  obtain ⟨T, hT⟩ := hl (ε / 2) (half_pos hε)
  have hfixed := Filter.eventually_all.mpr fun c ↦
    unitary_mark_fixed_moments q I h hp hi hs W A (fun _ ↦ c) Y hw hm hr hx hy
      (ε / 2) (half_pos hε)
  filter_upwards [hw, hx T, hfixed] with z hw' hx' hf
  intro c δ m r hd hu F hF
  refine (abs_sub_le _ (unitaryMarkLaw q I (W z) (A z) c (Y z) (fun _ ↦ F)) _).trans ?_
  have hbound := hT (W z) δ m r (A z) c (Y z) hd hu hw' hx' (fun _ ↦ F) (fun _ ↦ hF)
  exact (add_le_add (hf c F hF) hbound).trans_eq (by ring)

end Manin
