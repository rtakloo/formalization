import Manin.UnitaryFixed

/-! §32–33. Dyadic scales of selected slots, the size of a block
modulus, and the total cost of the auxiliary lists at each stage. -/

namespace Manin
open Real Filter Topology
open scoped Classical

variable {ι : Type} [Fintype ι] {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {F : Finset ℕ} {N : ℕ} {block : ι → ℕ}
    (w : UnitaryFixed E F N block) {L t : ℝ} {R : ι → ℝ}

/-- These bounds retain the actual shrunken endpoints, in addition to
the ambient block bounds used in the cost estimates. -/
def UnitaryListScales (L t : ℝ) (R : ι → ℝ) : Prop :=
  ∀ i, ∃ j : ℕ, R i = (2 : ℝ)^j ∧ exp (L * exp (-(w.b i*t))) ≤ R i ∧
    2 * R i ≤ exp (L * exp (-(w.a i*t)))

theorem unitary_list_scales (p : ι → ℕ) (hp : ∀ i, p i ∈ unitaryFixedSlot w L t i) :
    ∃ R, UnitaryListScales w L t R ∧
      ∀ i, p i ∈ unitaryWindow (unitarySplit E \ (F : Set ℕ)) (R i) (2 * R i) := by
  have hx (i : ι) := (unitary_mem_dyadic (exp_pos _)).mp (hp i)
  choose j hj using hx
  refine ⟨fun i => (2 : ℝ)^(j i), fun i => ⟨j i, rfl, (hj i).1, ?_⟩, fun i => ?_⟩
  · simpa only [pow_succ'] using (hj i).2.1
  · simpa only [pow_succ'] using (hj i).2.2

theorem unitary_list_full (hr : UnitaryListScales w L t R) (i : ι) :
    UnitaryFullScale N (block i) L t (R i) := by
  obtain ⟨j, hj, hl, hu⟩ := hr i
  exact ⟨j, w.a i, w.b i, hj, (w.bounds i).1, (w.bounds i).2.1, (w.bounds i).2.2, hl, hu⟩

theorem unitary_list_gap (hr : UnitaryListScales w L t R) (hl : 0 < L) (ht : 0 ≤ t)
    {i j : ι} (hij : block i < block j) :
    log (2 * R i) ≤ exp (-20 * ((N : ℝ) + 1) * unitaryBlockWidth N * t) * log (R j) :=
  unitary_scale_gap hl ht hij (unitary_list_full w hr i) (unitary_list_full w hr j)

/-- Manuscript blocks are numbered from highest to lowest. -/
noncomputable def unitaryListBlock (N : ℕ) (block : ι → ℕ) (b : ℕ) : Finset ι :=
  Finset.univ.filter fun i => block i = N + 1 - b

noncomputable def unitaryListU (N : ℕ) (block : ι → ℕ) (m : ℕ) (R : ι → ℝ) (b : ℕ) : ℝ :=
  ∑ i ∈ unitaryListBlock N block b, (m : ℝ) * log (2 * R i)

omit [IsGalois ℚ E] in
/-- Every auxiliary copy in the same dyadic ranges obeys the same cost
bound, even if different copies use different primes. -/
theorem unitary_list_modulus (m b : ℕ) (p : ι → ℕ)
    (hp : ∀ i ∈ unitaryListBlock N block b,
      p i ∈ unitaryWindow (unitarySplit E \ (F : Set ℕ)) (R i) (2 * R i)) :
    log (∏ i ∈ unitaryListBlock N block b, (p i : ℝ)^m) ≤ unitaryListU N block m R b := by
  have hpos (i : ι) (hi : i ∈ unitaryListBlock N block b) : 0 < (p i : ℝ) :=
    Nat.cast_pos.mpr (unitary_mem_window.mp (hp i hi)).1
  rw [log_prod _ _ (fun i hi => pow_ne_zero _ (hpos i hi).ne'), unitaryListU]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [log_pow]
  exact mul_le_mul_of_nonneg_left
    (log_le_log (hpos i hi) (unitary_mem_window.mp (hp i hi)).2.2.2.le) (Nat.cast_nonneg _)

private theorem list_log_nonneg (hr : UnitaryListScales w L t R) (i : ι) :
    0 ≤ log (2 * R i) := by
  obtain ⟨j, hj, _⟩ := hr i
  rw [hj, ← pow_succ']
  exact log_nonneg (one_le_pow₀ (by norm_num))

theorem unitary_list_upper (hr : UnitaryListScales w L t R) (m b : ℕ)
    (hb : (unitaryListBlock N block b).Nonempty) :
    ∃ i ∈ unitaryListBlock N block b,
      unitaryListU N block m R b ≤ (1 + (Fintype.card ι : ℝ) * m) * log (2 * R i) := by
  let S := unitaryListBlock N block b
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image (fun j => log (2 * R j)) hb
  refine ⟨i, hi, ?_⟩
  calc
    _ ≤ ∑ _j ∈ S, (m : ℝ) * log (2 * R i) :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hmax j hj) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ S))
          (Nat.cast_nonneg m)).trans (le_add_of_nonneg_left zero_le_one))
        (list_log_nonneg w hr i)

/-- The bound is simultaneous over all rounds, stages, last slots and
choices of the active slot, hence also the least scale in its block. -/
theorem unitary_list_cost (m : ℕ)
    (hb : ∀ b ∈ Finset.Icc 1 N, (unitaryListBlock N block b).Nonempty)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s : ℝ in atTop, ∀ (k : ℕ) (L : ℝ) (R : ι → ℝ),
      let t := s * (1 + unitaryScaleBeta N / 2)^k
      let T := (⌈exp (6 * unitaryBlockWidth N * t)⌉₊ : ℝ)
      0 < L → UnitaryListScales w L t R →
      ∀ (q i : ι) (b : ℕ), block q = 0 → b ∈ Finset.Icc 1 N → i ∈ unitaryListBlock N block b →
        |(log (R q) + T * (∑ j ∈ Finset.Ioc b N,
          (1+T)^(j-b-1) * unitaryListU N block m R j)) / log (R i)| ≤ ε := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp
    (unitary_scale_cost N (1 + (Fintype.card ι : ℝ) * m) (by positivity) he)
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop (0 : ℝ)] with s hs hs'
  intro k L R t T hl hr q i b hq hb' hi
  have hβ : 0 < unitaryScaleBeta N := by unfold unitaryScaleBeta; positivity
  have ht : A ≤ t := hs.trans (le_mul_of_one_le_right hs'
    (one_le_pow₀ (by linarith : 1 ≤ 1 + unitaryScaleBeta N / 2)))
  have hfull (j : ℕ) (u : ι) (hu : u ∈ unitaryListBlock N block j) :
      UnitaryFullScale N (N + 1 - j) L t (R u) :=
    (Finset.mem_filter.mp hu).2 ▸ unitary_list_full w hr u
  have hlast := unitary_list_full w hr q
  rw [hq] at hlast
  refine hA t ht L (R q) (R i) b (unitaryListU N block m R) hl hb' hlast (hfull b i hi) ?_ ?_
  · exact fun j _ => Finset.sum_nonneg fun u _ =>
      mul_nonneg (Nat.cast_nonneg _) (list_log_nonneg w hr u)
  · intro j hj
    have hm : j ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hb').1.trans (Finset.mem_Ioc.mp hj).1.le, (Finset.mem_Ioc.mp hj).2⟩
    obtain ⟨u, hu, hU⟩ := unitary_list_upper w hr m j (hb j hm)
    exact ⟨R u, hfull j u hu, hU⟩

/-- Inside a block the exact gap of the two shrunken slots applies
to the whole dyadic intervals, not only to the sampled primes. -/
theorem unitary_list_position_gap (hr : UnitaryListScales w L t R) (hl : 0 < L)
    {i j : ι} :
    log (2 * R i) ≤ exp (-(w.a i - w.b j) * t) * log (R j) := by
  obtain ⟨n, hn, _, hhi⟩ := hr i
  obtain ⟨m, hm, hlo, _⟩ := hr j
  have hp : 0 < R i := by rw [hn]; positivity
  have hp' : 0 < R j := by rw [hm]; positivity
  refine ((log_le_iff_le_exp (by positivity)).mpr hhi).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((le_log_iff_exp_le hp').mpr hlo) (exp_pos _).le)
  rw [mul_left_comm (exp _) L _, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hl.le

/-- The same last-prime error and the individual stage errors in the
discard estimate are negligible at these endpoints, uniformly through
the final round. Taking δ = 1/2 covers the stage term. -/
theorem unitary_list_discard {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (t : ℝ) (R : ι → ℝ), 0 ≤ t → t ≤ (1 - unitaryScaleBeta N) * log L →
      UnitaryListScales w L t R → ∀ i, exp (L ^ unitaryBlockWidth N) ≤ R i ∧
        (R i)^(-δ) ≤ ε * L ^ (-(1/2 : ℝ)) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (isLittleO_log_rpow_atTop (unitary_gamma_pos N)).bound hd,
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)).eventually (gt_mem_nhds he)]
    with L hl hlog hsmall
  intro t R ht hf hr i
  have hL := zero_lt_one.trans hl
  have hlo := (unitary_scale_bounds hL ht (unitary_list_full w hr i)).1
  have hγ := unitary_gamma_pos N
  have hpos : 0 < R i := by obtain ⟨j, hj, _⟩ := hr i; rw [hj]; positivity
  have hstart : 0 ≤ unitaryBlockStart N (block i) := by unfold unitaryBlockStart; positivity
  have hpow : L ^ unitaryBlockWidth N ≤ log (R i) := by
    rw [unitary_scale_beta] at hf
    rw [rpow_def_of_pos hL]
    calc
      _ ≤ exp (log L + -t) := exp_le_exp.mpr (by nlinarith [mul_pos hγ (log_pos hl)])
      _ = L * exp (-t) := by rw [exp_add, exp_log hL]
      _ ≤ _ := (le_mul_of_one_le_right (by positivity)
        (one_le_exp_iff.mpr (mul_nonneg hstart ht))).trans hlo
  refine ⟨(le_log_iff_exp_le hpos).mp hpow, ?_⟩
  rw [Real.norm_of_nonneg (log_pos hl).le, Real.norm_of_nonneg (by positivity)] at hlog
  calc
    _ ≤ exp (-log L) := by
      rw [rpow_def_of_pos hpos, exp_le_exp]
      linarith only [hlog, mul_le_mul_of_nonneg_left hpow hd.le]
    _ = L ^ (-(1/2 : ℝ)) * L ^ (-(1/2 : ℝ)) := by
      rw [exp_neg, exp_log hL, ← rpow_add hL, show -(1/2 : ℝ) + -(1/2) = -1 by norm_num,
        rpow_neg_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall.le (by positivity)

end Manin
