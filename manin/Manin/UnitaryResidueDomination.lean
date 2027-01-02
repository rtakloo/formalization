import Manin.UnitaryResidueCutoff

/-! Provisional A137. §30, v1 lines 7060–7069 and 7105–7141.
The conditioning uses the original weights throughout. A final record determines
each prefix record, and a joint residue fiber can contain several tuples. -/

namespace Manin

open Finset
open scoped Classical

variable {Ω R H : Type} {N : ℕ} {G P : Fin N → Type}
    [Fintype Ω] [DecidableEq R] [∀ b, DecidableEq (G b)]

/-- The prefix-record conditional mass, before either cutoff. -/
noncomputable def unitaryResidueMu (w : Ω → ℝ) (record : Ω → R)
    (residue : Ω → ∀ b, G b) (project : ∀ b, R → P b) (r : R) (b : Fin N) (y : G b) : ℝ :=
  let fiber := univ.filter (fun ω ↦ project b (record ω) = project b r)
  (∑ ω ∈ fiber.filter (fun ω ↦ residue ω b = y), w ω) / ∑ ω ∈ fiber, w ω

/-- Weight with the final record fixed and all coordinates from `k` onwards specified. -/
noncomputable def unitaryResidueSuffixWeight (w : Ω → ℝ) (record : Ω → R)
    (residue : Ω → ∀ b, G b) (r : R) (x : ∀ b, G b) (k : ℕ) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω ↦ record ω = r ∧ ∀ b, k ≤ b.val → residue ω b = x b), w ω

/-- The conditional mass at `y` given the final record and the strictly later residues. -/
noncomputable def unitaryResidueMuPlus (w : Ω → ℝ) (record : Ω → R)
    (residue : Ω → ∀ b, G b) (r : R) (x : ∀ b, G b) (b : Fin N) (y : G b) : ℝ :=
  unitaryResidueSuffixWeight w record residue r (Function.update x b y) b.val /
    unitaryResidueSuffixWeight w record residue r x (b.val + 1)

private lemma suffix_weight_zero_aux (w : Ω → ℝ) (record : Ω → R)
    (residue : Ω → ∀ b, G b) (r : R) (x : ∀ b, G b) :
    unitaryResidueSuffixWeight w record residue r x 0 =
      unitaryResiduePush (fun ω ↦ (record ω, residue ω)) w (r, x) := by
  simp [unitaryResidueSuffixWeight, unitaryResiduePush, Prod.mk.injEq, funext_iff]

private lemma suffix_weight_end_aux (w : Ω → ℝ) (record : Ω → R)
    (residue : Ω → ∀ b, G b) (r : R) (x : ∀ b, G b) :
    unitaryResidueSuffixWeight w record residue r x N = unitaryResiduePush record w r := by
  simp [unitaryResidueSuffixWeight, unitaryResiduePush, fun b : Fin N ↦ Nat.not_le_of_lt b.isLt]

/-- Reverse chain rule for the joint residue fiber, including zero-weight fibers. -/
theorem unitary_residue_reverse_chain (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (record : Ω → R)
    (residue : Ω → ∀ b, G b) (r : R) (x : ∀ b, G b) :
    unitaryResidueSuffixWeight w record residue r x 0 =
      unitaryResidueSuffixWeight w record residue r x N *
      ∏ b, unitaryResidueMuPlus w record residue r x b (x b) := by
  let S := unitaryResidueSuffixWeight w record residue r x
  have hstep (k : ℕ) : S (k + 1) * (S k / S (k + 1)) = S k := by
    by_cases hz : S (k + 1) = 0
    · have hle : S k ≤ S (k + 1) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ ↦ hw ω
        intro ω hω
        obtain ⟨hmem, hr, hx⟩ := mem_filter.mp hω
        exact mem_filter.mpr ⟨hmem, hr, fun b hb ↦ hx b (Nat.le_of_succ_le hb)⟩
      rw [hz, zero_mul]
      exact le_antisymm (sum_nonneg fun ω _ ↦ hw ω) (hle.trans_eq hz)
    · exact mul_div_cancel₀ _ hz
  have ht (k : ℕ) : S 0 = S k * ∏ i ∈ range k, S i / S (i + 1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [prod_range_succ, mul_comm _ (S k / S (k + 1)), ← mul_assoc, hstep, ih]
  simpa only [unitaryResidueMuPlus, Function.update_eq_self, S,
    Fin.prod_univ_eq_prod_range (fun k ↦ S k / S (k + 1)) N] using ht N

/-- In a zero-weight final fiber every tuple has weight zero, and if there is at least
one block then the last conditional ratio vanishes. -/
theorem unitary_residue_zero_fiber (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (record : Ω → R)
    (residue : Ω → ∀ b, G b) (r : R) (x : ∀ b, G b)
    (hz : unitaryResidueSuffixWeight w record residue r x N = 0) :
    (∀ ω, record ω = r → w ω = 0) ∧
      (0 < N → ∏ b, unitaryResidueMuPlus w record residue r x b (x b) = 0) := by
  constructor
  · rw [suffix_weight_end_aux, unitaryResiduePush, sum_eq_zero_iff_of_nonneg fun ω _ ↦ hw ω] at hz
    exact fun ω hω ↦ hz ω (mem_filter.mpr ⟨mem_univ _, hω⟩)
  · intro hN
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    exact prod_eq_zero (mem_univ (Fin.last k)) (by simp [unitaryResidueMuPlus, hz])

variable [Fintype H] [DecidableEq H] [∀ b, Fintype (G b)]

/-- The two cutoffs and the refinement inequality at every block, as in §30. -/
def unitaryResidueGood (w : Ω → ℝ) (record : Ω → R) (residue : Ω → ∀ b, G b)
    (project : ∀ b, R → P b) (red : ∀ b, G b → H) (n : ℕ) (δ δ' q t : ℝ)
    (r : R) (x : ∀ b, G b) : Prop :=
  ∀ b, let μ := unitaryResidueMu w record residue project r b
       red b (x b) ∉ unitaryResidueOmega n δ q (red b) μ ∧
       q ^ (-δ') ≤ unitaryResidueMass n δ q (red b) μ ∧
       unitaryResidueMuPlus w record residue r x b (x b) ≤ Real.exp t * μ (x b)

private lemma residue_product_bound_aux (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (record : Ω → R)
    (residue : Ω → ∀ b, G b) (project : ∀ b, R → P b) (red : ∀ b, G b → H)
    (n : ℕ) (δ δ' q t : ℝ) (r : R) (x : ∀ b, G b) :
    (if unitaryResidueGood w record residue project red n δ δ' q t r x then
      unitaryResidueSuffixWeight w record residue r x 0 else 0) ≤
    unitaryResiduePush record w r * (Real.exp (N * t) *
      ∏ b, unitaryResidueNu n δ δ' q (red b) (unitaryResidueMu w record residue project r b)
        (x b)) := by
  have hs : 0 ≤ unitaryResiduePush record w r := sum_nonneg fun ω _ ↦ hw ω
  split_ifs with hg
  · have he : Real.exp (N * t) = ∏ _b : Fin N, Real.exp t := by
      rw [Real.exp_nat_mul, prod_const, card_univ, Fintype.card_fin]
    rw [unitary_residue_reverse_chain w hw, suffix_weight_end_aux, he, ← prod_mul_distrib]
    refine mul_le_mul_of_nonneg_left (prod_le_prod (fun b _ ↦ div_nonneg
      (sum_nonneg fun ω _ ↦ hw ω) (sum_nonneg fun ω _ ↦ hw ω)) ?_) hs
    intro b _
    obtain ⟨hout, hm, hplus⟩ := hg b
    simpa only [unitaryResidueNu, if_pos hm, if_pos hout] using hplus
  · refine mul_nonneg hs (mul_nonneg (Real.exp_pos _).le (prod_nonneg fun b _ ↦ ?_))
    unfold unitaryResidueNu
    split_ifs
    · exact le_rfl
    · exact div_nonneg (sum_nonneg fun ω _ ↦ hw ω) (sum_nonneg fun ω _ ↦ hw ω)
    · exact le_rfl

private lemma residue_sum_fibers_aux {A : Type} [Fintype A] [DecidableEq A]
    (w : Ω → ℝ) (key : Ω → A) (f : A → ℝ) :
    ∑ ω, w ω * f (key ω) = ∑ a, unitaryResiduePush key w a * f a := by
  rw [← sum_fiberwise univ key (fun ω ↦ w ω * f (key ω))]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [unitaryResiduePush, sum_mul]
  exact sum_congr rfl fun ω hω ↦ by rw [(mem_filter.mp hω).2]

/-- Domination for nonnegative tests of the final record and the entire residue vector.
The weights need no normalization or independence, so the same estimate applies to averages. -/
theorem unitary_residue_domination [Fintype R] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (record : Ω → R) (residue : Ω → ∀ b, G b) (project : ∀ b, R → P b)
    (red : ∀ b, G b → H) (n : ℕ) (δ δ' q t : ℝ) (Φ : R → (∀ b, G b) → ℝ)
    (hΦ : ∀ r x, 0 ≤ Φ r x) :
    (∑ ω, w ω * if unitaryResidueGood w record residue project red n δ δ' q t
      (record ω) (residue ω) then Φ (record ω) (residue ω) else 0) ≤
    Real.exp (N * t) * ∑ ω, w ω * ∑ x, Φ (record ω) x *
      ∏ b, unitaryResidueNu n δ δ' q (red b)
        (unitaryResidueMu w record residue project (record ω) b) (x b) := by
  rw [residue_sum_fibers_aux w (fun ω ↦ (record ω, residue ω)) (fun z ↦
      if unitaryResidueGood w record residue project red n δ δ' q t z.1 z.2 then
        Φ z.1 z.2 else 0), Fintype.sum_prod_type,
    residue_sum_fibers_aux w record (fun r ↦ ∑ x, Φ r x *
      ∏ b, unitaryResidueNu n δ δ' q (red b) (unitaryResidueMu w record residue project r b)
        (x b)), mul_sum]
  refine sum_le_sum fun r _ ↦ ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  have h := mul_le_mul_of_nonneg_right
    (residue_product_bound_aux w hw record residue project red n δ δ' q t r x) (hΦ r x)
  rw [suffix_weight_zero_aux, ite_mul, zero_mul] at h
  rw [mul_ite, mul_zero]
  exact h.trans_eq (by ring)

end Manin
