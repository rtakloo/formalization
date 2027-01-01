import Manin.UnitaryActualCuspPartial
import Manin.UnitaryPlace
import Mathlib.Analysis.PSeries

/-! Provisional A84. Proposition 27.1, arXiv:2612.37749v1, §27 lines 6465–6480.

For a fixed residual tuple the small-product branch uses one fixed plane.
The geometry must supply the height and index bounds, the exceptional integer
from Lemma 23.2 for all labels, the local probabilities including the discarded
chart and their product bound. We use only the resulting hypotheses on E and
contact. The large-prime branch and the reciprocal residual sum are separate.
-/

namespace Manin

open Filter NumberField
open scoped Classical nonZeroDivisors

private theorem cusp_small_sqrt_step {x y : ℝ} (hx : 0 ≤ x) (hxy : x + 1 ≤ y) :
    2 * √x + (√y)⁻¹ ≤ 2 * √(x + 1) := by
  have h : 0 < √(x + 1) := Real.sqrt_pos.2 (by linarith)
  have h' : √(x + 1) ≤ √y := Real.sqrt_le_sqrt hxy
  refine (add_le_add_left ((inv_le_inv₀ (h.trans_le h') h).mpr h') _).trans ?_
  rw [add_comm, ← le_sub_iff_add_le, inv_le_iff_one_le_mul₀ h]
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt (show 0 ≤ x + 1 by linarith),
    sq_nonneg (√(x + 1) - √x)]

/-- Distinct positive integers have the same upper bound as the initial segment
of their cardinality. Remove the largest element and use the square-root increment. -/
private theorem cusp_small_sqrt_sum (s : Finset ℕ) (hs : ∀ p ∈ s, 0 < p) :
    ∑ p ∈ s, (√(p : ℝ))⁻¹ ≤ 2 * √(s.card : ℝ) := by
  induction' s using Finset.strongInductionOn with s ih
  rcases s.eq_empty_or_nonempty with he | he
  · simp [he]
  let p := s.max' he
  have hp : p ∈ s := s.max'_mem he
  have hc : s.card ≤ p := by
    have hsub : s ⊆ Finset.Icc 1 p := fun k hk ↦
      Finset.mem_Icc.mpr ⟨hs k hk, s.le_max' k hk⟩
    simpa using Finset.card_le_card hsub
  have h := ih (s.erase p) (Finset.erase_ssubset hp)
    (fun k hk ↦ hs k (Finset.mem_of_mem_erase hk))
  rw [← Finset.sum_erase_add s (fun k ↦ (√(k : ℝ))⁻¹) hp, ← Finset.card_erase_add_one hp,
    Nat.cast_add, Nat.cast_one]
  exact (add_le_add_right h _).trans (cusp_small_sqrt_step (by positivity)
    (by exact_mod_cast (Finset.card_erase_add_one hp).trans_le hc))

private theorem cusp_small_exceptional {B D : ℝ} (hb : 0 < B) (hD : 0 ≤ D)
    {E : ℕ} (he : 1 ≤ E) (hE : (E : ℝ) ≤ B ^ D) :
    ∑ p ∈ E.primeFactors, (√(p : ℝ))⁻¹ ≤
      2 * √(D / Real.log 2) * √(Real.log B) := by
  have hprod : 2 ^ E.primeFactors.card ≤ E := by
    calc
      2 ^ E.primeFactors.card = ∏ _p ∈ E.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ E.primeFactors, p := Finset.prod_le_prod (fun _ _ ↦ by norm_num)
        fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ E := Nat.le_of_dvd he (Nat.prod_primeFactors_dvd E)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : (E.primeFactors.card : ℝ) ≤ D / Real.log 2 * Real.log B := by
    have h := Real.log_le_log (show (0 : ℝ) < 2 ^ E.primeFactors.card by positivity)
      ((show (2 : ℝ) ^ E.primeFactors.card ≤ E by exact_mod_cast hprod).trans hE)
    rw [Real.log_pow, Real.log_rpow hb] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
    exact h
  rw [mul_assoc, ← Real.sqrt_mul (div_nonneg hD hlog.le)]
  exact (cusp_small_sqrt_sum _ fun _ hp ↦ Nat.pos_of_mem_primeFactors hp).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc) (by norm_num))

private noncomputable def cuspSmallCost (E : ℕ) (C : ℝ) (p : ℕ) :=
  if p ∣ E then C else C / p

private noncomputable def cuspSmallWeight (E : ℕ) (p : ℕ) :=
  if p ∣ E then (√(p : ℝ))⁻¹ else (p : ℝ) ^ (-(3 / 2 : ℝ))

private theorem cusp_small_weight_nonneg (E p : ℕ) : 0 ≤ cuspSmallWeight E p := by
  unfold cuspSmallWeight
  split <;> positivity

private theorem cusp_small_euler (N D : ℝ) (hN : 0 ≤ N) (hD : 0 ≤ D) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (B : ℝ) (E : ℕ) (U : Finset ℕ),
      Real.exp 1 ≤ B → 1 ≤ E → (E : ℝ) ≤ B ^ D →
      (∀ p ∈ U, p.Prime) →
      ∏ p ∈ U, (1 + N * cuspSmallWeight E p) ≤ Real.exp (A * √(Real.log B)) := by
  let f : ℕ → ℝ := fun p ↦ (p : ℝ) ^ (-(3 / 2 : ℝ))
  have hf : Summable f := Real.summable_nat_rpow.mpr (by norm_num)
  have hf0 : ∀ p, 0 ≤ f p := fun _ ↦ by unfold f; positivity
  let T := ∑' p, f p
  have hT : 0 ≤ T := tsum_nonneg hf0
  refine ⟨N * (2 * √(D / Real.log 2) + T), by positivity, ?_⟩
  intro B E U hb he hE hu
  have hb' : 0 < B := (Real.exp_pos _).trans_le hb
  have hroot : 1 ≤ √(Real.log B) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((Real.le_log_iff_exp_le hb').mpr hb)
  have hsub : U.filter (· ∣ E) ⊆ E.primeFactors := by
    intro p hp
    obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hu p hp, hd, Nat.ne_of_gt he⟩
  have hsum : ∑ p ∈ U, cuspSmallWeight E p ≤
      (2 * √(D / Real.log 2) + T) * √(Real.log B) := by
    rw [← Finset.sum_filter_add_sum_filter_not U (· ∣ E), add_mul]
    apply add_le_add
    · calc
        _ = ∑ p ∈ U.filter (· ∣ E), (√(p : ℝ))⁻¹ :=
          Finset.sum_congr rfl fun p hp ↦ if_pos (Finset.mem_filter.mp hp).2
        _ ≤ ∑ p ∈ E.primeFactors, (√(p : ℝ))⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ ≤ _ := cusp_small_exceptional hb' hD he hE
    · calc
        _ = ∑ p ∈ U.filter (fun p ↦ ¬p ∣ E), f p :=
          Finset.sum_congr rfl fun p hp ↦ if_neg (Finset.mem_filter.mp hp).2
        _ ≤ T := hf.sum_le_tsum _ fun p _ ↦ hf0 p
        _ ≤ _ := le_mul_of_one_le_right hT hroot
  calc
    _ ≤ ∏ p ∈ U, Real.exp (N * cuspSmallWeight E p) :=
      Finset.prod_le_prod (fun p _ ↦ by
        exact add_nonneg zero_le_one (mul_nonneg hN (cusp_small_weight_nonneg E p)))
        fun _ _ ↦ by rw [add_comm]; exact Real.add_one_le_exp _
    _ ≤ _ := by
      rw [← Real.exp_sum, ← Finset.mul_sum, mul_assoc]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum hN)

private theorem cusp_small_scale {δ B C : ℝ} (hb : 0 < B) (hC : 0 ≤ C)
    (E : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (hP : B ^ δ ≤ ∏ p ∈ P, (p : ℝ)) :
    (∏ p ∈ P, (p : ℝ)⁻¹) * (∏ p ∈ P, cuspSmallCost E C p) ≤
      B ^ (-(δ / 2)) * ∏ p ∈ P, (C * cuspSmallWeight E p) := by
  have hfactor : ∀ p ∈ P, (p : ℝ)⁻¹ * cuspSmallCost E C p =
      (p : ℝ) ^ (-(1 / 2 : ℝ)) * (C * cuspSmallWeight E p) := by
    intro p h
    have hpos : 0 < (p : ℝ) := by exact_mod_cast (hp p h).pos
    unfold cuspSmallCost cuspSmallWeight
    split
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le, mul_left_comm,
        ← Real.rpow_add hpos, show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num,
        Real.rpow_neg_one, mul_comm]
    · rw [mul_left_comm, ← Real.rpow_add hpos,
        show -(1 / 2 : ℝ) + -(3 / 2) = -1 + -1 by norm_num,
        Real.rpow_add hpos, Real.rpow_neg_one, div_eq_mul_inv]
      ring
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun p _ ↦
    mul_nonneg hC (cusp_small_weight_nonneg E p))
  have hprod : ∀ s : Finset ℕ, ∏ p ∈ s, (p : ℝ) ^ (-(1 / 2 : ℝ)) =
      (∏ p ∈ s, (p : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      rw [Finset.prod_insert hp, Finset.prod_insert hp, ih, Real.mul_rpow (by positivity)
        (by positivity)]
  rw [hprod, show -(δ / 2) = δ * -(1 / 2 : ℝ) by ring, Real.rpow_mul hb.le]
  exact Real.rpow_le_rpow_of_exponent_nonpos (Real.rpow_pos_of_pos hb _) hP (by norm_num)

variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) {S : Finset ℕ} {δ C D : ℝ}

private theorem cusp_small_choices (E : ℕ) (hC : 0 ≤ C) (P : Finset ℕ) :
    (∑ _v ∈ Fintype.piFinset (fun p : ↥P ↦ unitaryLinearPlaces K p.val),
      ∏ p ∈ P, (C * cuspSmallWeight E p)) ≤
      ∏ p ∈ P, (((∑ i, Module.finrank ℚ (K i) : ℕ) : ℝ) * C * cuspSmallWeight E p) := by
  rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset, Nat.cast_prod,
    Finset.prod_coe_sort P (fun p ↦ ((unitaryLinearPlaces K p).card : ℝ))]
  simp_rw [mul_assoc]
  rw [Finset.prod_mul_distrib (f := fun _ ↦ ((∑ i, Module.finrank ℚ (K i) : ℕ) : ℝ))
      (g := fun p ↦ C * cuspSmallWeight E p)]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun p _ ↦
    mul_nonneg hC (cusp_small_weight_nonneg E p))
  refine Finset.prod_le_prod (fun _ _ ↦ by positivity) fun p _ ↦ ?_
  exact Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (unitary_places_card K p))

private theorem cusp_small_finite {B : ℝ} (hb : 0 < B) (hC : 0 ≤ C)
    (E : ℕ) (M : UnitaryTuple q) (R : Finset (UnitaryCuspInsertion K))
    (contact : UnitaryCuspInsertion K → ℝ)
    (hc : ∀ t ∈ R.filter (unitaryCuspEligible q S M), 0 ≤ contact t ∧
      B ^ δ ≤ (∏ p ∈ t.1, (p : ℝ)) ∧ (∏ p ∈ t.1, (p : ℝ)) < B ^ (2 * δ) ∧
      contact t ≤ ∏ p ∈ t.1, cuspSmallCost E C p) :
    let U := (R.filter (unitaryCuspEligible q S M)).biUnion fun t ↦ t.1
    (∑ t ∈ R.filter (unitaryCuspEligible q S M),
      (∏ p ∈ t.1, (p : ℝ)⁻¹) * contact t) ≤
      B ^ (-(δ / 2)) * ∏ p ∈ U, (1 +
        ((∑ i, Module.finrank ℚ (K i) : ℕ) : ℝ) * C * cuspSmallWeight E p) := by
  let V := R.filter (unitaryCuspEligible q S M)
  let U := V.biUnion fun t ↦ t.1
  let W := fun P : Finset ℕ ↦ Fintype.piFinset (fun p : ↥P ↦ unitaryLinearPlaces K p.val)
  let g := fun t : UnitaryCuspInsertion K ↦ ∏ p ∈ t.1, (C * cuspSmallWeight E p)
  have hsub : V ⊆ U.powerset.sigma W := by
    intro t ht
    refine Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr ?_, Fintype.mem_piFinset.mpr ?_⟩
    · exact fun p hp ↦ Finset.mem_biUnion.mpr ⟨t, ht, hp⟩
    · exact (Finset.mem_filter.mp ht).2.2.2.1
  calc
    _ ≤ ∑ t ∈ V, B ^ (-(δ / 2)) * g t := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have hp := (Finset.mem_filter.mp ht).2.2.1
      refine (mul_le_mul_of_nonneg_left (hc t ht).2.2.2
        (Finset.prod_nonneg fun _ _ ↦ by positivity)).trans ?_
      exact cusp_small_scale hb hC E t.1 (fun p h ↦ (hp p h).1) (hc t ht).2.1
    _ ≤ ∑ t ∈ U.powerset.sigma W, B ^ (-(δ / 2)) * g t :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦
        mul_nonneg (Real.rpow_nonneg hb.le _) (Finset.prod_nonneg fun p _ ↦
          mul_nonneg hC (cusp_small_weight_nonneg E p))
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_sigma, Finset.prod_one_add]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun P _ ↦ cusp_small_choices (K := K) E hC P)
        (Real.rpow_nonneg hb.le _)

/-- The small-product Euler bound is uniform in the residual tuple, the candidate
set and the exceptional integer. The enlarged sum keeps all possible labelled places. -/
theorem unitary_actual_cusp_small_euler (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (B : ℝ) (E : ℕ) (M : UnitaryTuple q)
      (R : Finset (UnitaryCuspInsertion K)) (contact : UnitaryCuspInsertion K → ℝ),
      Real.exp 1 ≤ B → 1 ≤ E → (E : ℝ) ≤ B ^ D →
      (∀ t ∈ R.filter (unitaryCuspEligible q S M), 0 ≤ contact t ∧
        B ^ δ ≤ (∏ p ∈ t.1, (p : ℝ)) ∧ (∏ p ∈ t.1, (p : ℝ)) < B ^ (2 * δ) ∧
        contact t ≤ ∏ p ∈ t.1, (if p ∣ E then C else C / p)) →
      (∑ t ∈ R.filter (unitaryCuspEligible q S M),
        (∏ p ∈ t.1, (p : ℝ)⁻¹) * contact t) ≤
        B ^ (-(δ / 2)) * Real.exp (A * √(Real.log B)) := by
  let N := ((∑ i, Module.finrank ℚ (K i) : ℕ) : ℝ) * C
  obtain ⟨A, hA, h⟩ := cusp_small_euler N D (by unfold N; positivity) hD
  refine ⟨A, hA, ?_⟩
  intro B E M R contact hb he hE hc
  have hb' : 0 < B := (Real.exp_pos _).trans_le hb
  refine (cusp_small_finite q hb' hC E M R contact hc).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hb'.le _)
  apply h B E _ hb he hE
  intro p hp
  obtain ⟨t, ht, hpt⟩ := Finset.mem_biUnion.mp hp
  exact ((Finset.mem_filter.mp ht).2.2.1 p hpt).1

private theorem cusp_small_absorb {A : ℝ} (hd : 0 < δ) :
    ∀ᶠ B : ℝ in atTop, Real.exp 1 ≤ B ∧
      B ^ (-(δ / 2)) * Real.exp (A * √(Real.log B)) ≤ B ^ (-(δ / 4)) := by
  filter_upwards [eventually_ge_atTop (Real.exp 1),
    eventually_ge_atTop (Real.exp ((4 * A / δ) ^ 2))] with B hb hB
  have hb' : 0 < B := (Real.exp_pos _).trans_le hb
  have hl : (4 * A / δ) ^ 2 ≤ Real.log B := (Real.le_log_iff_exp_le hb').mpr hB
  have hs : 4 * A / δ ≤ √(Real.log B) :=
    (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hl)
  have h : A * √(Real.log B) ≤ δ / 4 * Real.log B := by
    have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hs)
      (Real.sqrt_nonneg (Real.log B))
    nlinarith [congrArg (δ * ·) (Real.sq_sqrt ((sq_nonneg _).trans hl))]
  refine ⟨hb, ?_⟩
  rw [Real.rpow_def_of_pos hb', Real.rpow_def_of_pos hb', ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Supply the small-product saving for the insertion hypothesis of A83.
The bound is uniform over all finite candidate sets and all residual tuples. -/
theorem unitary_actual_cusp_small_insertion (hd : 0 < δ) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∀ᶠ B : ℝ in atTop, ∀ (E : ℕ) (M : UnitaryTuple q)
      (R : Finset (UnitaryCuspInsertion K)) (contact : UnitaryCuspInsertion K → ℝ),
      1 ≤ E → (E : ℝ) ≤ B ^ D →
      (∀ t ∈ R.filter (unitaryCuspEligible q S M), 0 ≤ contact t ∧
        B ^ δ ≤ (∏ p ∈ t.1, (p : ℝ)) ∧ (∏ p ∈ t.1, (p : ℝ)) < B ^ (2 * δ) ∧
        contact t ≤ ∏ p ∈ t.1, (if p ∣ E then C else C / p)) →
      (∑ t ∈ R.filter (unitaryCuspEligible q S M),
        (∏ p ∈ t.1, (p : ℝ)⁻¹) * contact t) ≤ B ^ (-(δ / 4)) := by
  obtain ⟨A, _, h⟩ := unitary_actual_cusp_small_euler q (S := S) (δ := δ) hC hD
  filter_upwards [cusp_small_absorb (A := A) hd] with B hB
  intro E M R contact he hE hc
  exact (h B E M R contact hB.1 he hE hc).trans hB.2

end Manin
