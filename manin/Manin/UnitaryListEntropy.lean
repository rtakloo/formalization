import Manin.UnitaryFrameScale
import Mathlib.Data.Matrix.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-! Provisional A134. §§30, 32, v1 lines 6942–6946, 6974–7002 and
7439–7465. The block count is `N` and the matrix dimension is `D`.
The preceding record, the retained length and the list entries are fixed.
Only the mark and the reductions contribute to the alphabet. -/

namespace Manin

open Real Filter
open scoped Classical

variable {ι : Type} [Fintype ι] {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {F : Finset ℕ} {N b T r : ℕ} {block : ι → ℕ} {R : ι → ℝ}

/-- Each copy of a later block has its own tag, even when prime choices coincide. -/
abbrev UnitaryListCopy (N b T : ℕ) :=
  Σ j : ↥(Finset.Ioc b N), Fin ((T + 1) ^ (j.val - b - 1))

/-- The actual modulus of a single copy, using manuscript block numbering. -/
noncomputable def unitaryListModulus (block : ι → ℕ) (m : ℕ)
    (c : UnitaryListCopy N b T) (p : ι → ℕ) : ℕ :=
  ∏ i ∈ unitaryListBlock N block c.1.val, p i ^ m

/-- The cost of one list. The multiplicities are those of the tagged copies. -/
noncomputable def unitaryListDelta (N : ℕ) (block : ι → ℕ) (m T : ℕ)
    (R : ι → ℝ) (b : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ioc b N, (1 + (T : ℝ)) ^ (j - b - 1) * unitaryListU N block m R j

/-- There are no later blocks at the final stage. -/
theorem unitary_list_last (m : ℕ) (R : ι → ℝ) (p : UnitaryListCopy N N T → ι → ℕ) :
    (∏ c, unitaryListModulus block m c (p c)) = 1 ∧ unitaryListDelta N block m T R N = 0 := by
  letI : IsEmpty (UnitaryListCopy N N T) := ⟨fun c ↦
    let hc := Finset.mem_Ioc.mp c.1.property
    (not_lt_of_ge hc.2) hc.1⟩
  simp only [Finset.univ_eq_empty, Finset.prod_empty, unitaryListDelta, Finset.Ioc_self,
    Finset.sum_empty, and_self]

omit [IsGalois ℚ E] in
private theorem list_modulus_pos (m : ℕ) (c : UnitaryListCopy N b T) (p : ι → ℕ)
    (hp : ∀ i ∈ unitaryListBlock N block c.1.val,
      p i ∈ unitaryWindow (unitarySplit E \ (F : Set ℕ)) (R i) (2 * R i)) :
    0 < unitaryListModulus block m c p :=
  Finset.prod_pos fun i hi ↦ pow_pos (unitary_mem_window.mp (hp i hi)).1 m

omit [IsGalois ℚ E] in
/-- The logarithmic costs add over the actual copies in one list. For
`b = N` the product is one and the cost is zero. -/
theorem unitary_list_product (m : ℕ) (p : UnitaryListCopy N b T → ι → ℕ)
    (hp : ∀ c, ∀ i ∈ unitaryListBlock N block c.1.val,
      p c i ∈ unitaryWindow (unitarySplit E \ (F : Set ℕ)) (R i) (2 * R i)) :
    (∏ c, (unitaryListModulus block m c (p c) : ℝ)) ≤
      exp (unitaryListDelta N block m T R b) := by
  rw [Fintype.prod_sigma, unitaryListDelta, ← Finset.sum_coe_sort, exp_sum]
  refine Finset.prod_le_prod (fun _ _ ↦ by positivity) fun j _ ↦ ?_
  calc
    _ ≤ ∏ _k : Fin ((T + 1) ^ (j.val - b - 1)), exp (unitaryListU N block m R j.val) := by
      refine Finset.prod_le_prod (fun _ _ ↦ Nat.cast_nonneg _) fun k _ ↦ ?_
      have hpos := list_modulus_pos m ⟨j, k⟩ (p ⟨j, k⟩) (hp ⟨j, k⟩)
      apply (log_le_iff_le_exp (Nat.cast_pos.mpr hpos)).mp
      simpa only [unitaryListModulus, Nat.cast_prod, Nat.cast_pow] using
        unitary_list_modulus m j.val (p ⟨j, k⟩) (hp ⟨j, k⟩)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← exp_nat_mul]
      simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, add_comm (T : ℝ)]

/-- The mark and the reductions of the first `r` lists, with the entire
array of prime choices held fixed. -/
abbrev UnitaryListAlphabet (κ : Type) (D : ℕ) (block : ι → ℕ) (m : ℕ)
    (p : Fin T → UnitaryListCopy N b T → ι → ℕ) (hr : r < T) :=
  κ × (∀ l : Fin r, ∀ c : UnitaryListCopy N b T, Matrix (Fin D) (Fin D)
    (ZMod (unitaryListModulus block m c (p (Fin.castLE hr.le l) c))))

omit [IsGalois ℚ E] in
/-- Bound the whole alphabet at fixed entries. The finite assertion
uses the positivity of each modulus, including the unit modulus. -/
theorem unitary_list_alphabet (κ : Type) [Fintype κ] (D m : ℕ)
    (p : Fin T → UnitaryListCopy N b T → ι → ℕ) (hr : r < T)
    (hp : ∀ l c, ∀ i ∈ unitaryListBlock N block c.1.val,
      p l c i ∈ unitaryWindow (unitarySplit E \ (F : Set ℕ)) (R i) (2 * R i)) :
    Finite (UnitaryListAlphabet κ D block m p hr) ∧
      (Nat.card (UnitaryListAlphabet κ D block m p hr) : ℝ) ≤
        (Fintype.card κ : ℝ) * exp ((D : ℝ) ^ 2 * T * unitaryListDelta N block m T R b) := by
  let μ (l : Fin T) (c : UnitaryListCopy N b T) := unitaryListModulus block m c (p l c)
  have hpos (l : Fin T) (c : UnitaryListCopy N b T) : 0 < μ l c :=
    list_modulus_pos m c _ (hp l c)
  letI (l : Fin T) (c : UnitaryListCopy N b T) : NeZero (μ l c) := ⟨(hpos l c).ne'⟩
  have hprod (l : Fin T) : (∏ c, (μ l c : ℝ)) ≤ exp (unitaryListDelta N block m T R b) :=
    unitary_list_product m (p l) (hp l)
  have hcost : 1 ≤ exp (unitaryListDelta N block m T R b) := by
    let l : Fin T := ⟨0, Nat.zero_lt_of_lt hr⟩
    refine le_trans ?_ (hprod l)
    rw [← Nat.cast_prod, Nat.one_le_cast]
    exact Finset.prod_pos fun c _ ↦ hpos l c
  have hmatrix (n : ℕ) : Nat.card (Matrix (Fin D) (Fin D) (ZMod n)) = n ^ (D ^ 2) := by
    change Nat.card (Fin D → Fin D → ZMod n) = _
    rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← pow_mul, sq]
  refine ⟨inferInstance, ?_⟩
  simp only [UnitaryListAlphabet, Nat.card_prod, Nat.card_eq_fintype_card (α := κ),
    Nat.card_pi, hmatrix, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc
    _ ≤ ∏ _l : Fin r, exp (unitaryListDelta N block m T R b) ^ (D ^ 2) := by
      refine Finset.prod_le_prod (fun _ _ ↦ by positivity) fun l _ ↦ ?_
      rw [Finset.prod_pow]
      exact pow_le_pow_left₀ (by positivity) (hprod (Fin.castLE hr.le l)) _
    _ ≤ (exp (unitaryListDelta N block m T R b) ^ (D ^ 2)) ^ T := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_right₀ (one_le_pow₀ hcost) hr.le
    _ = _ := by
      rw [← exp_nat_mul, ← exp_nat_mul, Nat.cast_pow, mul_left_comm (T : ℝ), ← mul_assoc]

/-- One threshold works for all rounds, including the terminal grid
endpoint, and every slot of every ordinary block. The exponent `A`
in the mark bound is common to the stages. -/
theorem unitary_list_entropy (w : UnitaryFixed E F N block) (D m : ℕ)
    (hb : ∀ b ∈ Finset.Icc 1 N, (unitaryListBlock N block b).Nonempty)
    {C A ε : ℝ} (hc : 1 ≤ C) (ha : 0 ≤ A) (he : 0 < ε) :
    ∀ᶠ s : ℝ in atTop, ∀ (k : ℕ) (L : ℝ) (R : ι → ℝ),
      let t := s * (1 + unitaryScaleBeta N / 2) ^ k
      let T := ⌈exp (6 * unitaryBlockWidth N * t)⌉₊
      0 < L → UnitaryListScales w L t R →
      ∀ (q i : ι) (b κ : ℕ), block q = 0 → b ∈ Finset.Icc 1 N →
        i ∈ unitaryListBlock N block b → (κ : ℝ) ≤ unitaryFrameScale C L t ^ A →
        (κ : ℝ) * exp ((D : ℝ) ^ 2 * T * unitaryListDelta N block m T R b) ≤ R i ^ ε := by
  let δ := ε / (A + (D : ℝ) ^ 2 + 1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [unitary_list_cost w m hb hd, unitary_frame_scale w hc hd,
    eventually_ge_atTop (0 : ℝ)] with s hcost hframe hs
  intro k L R t T hl hr q i b κ hq hb' hi hκ
  have ht : 0 ≤ t := mul_nonneg hs
    (pow_nonneg (add_nonneg zero_le_one (half_pos (unitary_beta_range N).1).le) _)
  have hlog (j : ι) : 0 < log (R j) :=
    lt_of_lt_of_le (by positivity) (unitary_scale_bounds hl ht (unitary_list_full w hr j)).1
  have hpos : 0 < R i := (exp_pos _).trans_le (hr i).choose_spec.2.1
  have hδ := (div_le_iff₀ (hlog i)).mp
    ((le_abs_self _).trans (hcost k L R hl hr q i b hq hb' hi))
  have hΔ : (T : ℝ) * unitaryListDelta N block m T R b ≤ δ * log (R i) :=
    (le_add_of_nonneg_left (hlog q).le).trans hδ
  have hf := hframe k L R hl hr i
  have hmark : (κ : ℝ) ≤ exp (log (R i) * δ * A) := by
    refine hκ.trans ((rpow_le_rpow (zero_le_one.trans hf.1) hf.2.le ha).trans ?_)
    rw [rpow_def_of_pos hpos, rpow_def_of_pos (exp_pos _), log_exp]
  refine (mul_le_mul_of_nonneg_right hmark (exp_pos _).le).trans ?_
  rw [← exp_add, rpow_def_of_pos hpos, exp_le_exp, mul_assoc ((D : ℝ) ^ 2)]
  calc
    _ ≤ log (R i) * δ * A + (D : ℝ) ^ 2 * (δ * log (R i)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hΔ (sq_nonneg _))
    _ ≤ log (R i) * (δ * (A + (D : ℝ) ^ 2 + 1)) := by
      nlinarith only [mul_pos (hlog i) hd]
    _ = _ := by
      rw [show δ * (A + (D : ℝ) ^ 2 + 1) = ε from div_mul_cancel₀ _ (by positivity)]

end Manin
