import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lemma 30.1. Relative frequencies on the fibers of a finite record.
A coarse record is obtained by applying a function to the fine record. -/
namespace Manin

open Finset Filter Real

noncomputable def entropyStep (t : ℝ) : ℝ := min t 1 / 4

noncomputable def entropyGrid (t : ℝ) (k : ℕ) : ℝ :=
  exp (-(k : ℝ) * entropyStep t)

/-- Subtract the slope of the positive part at the old frequency.
This linear correction has mean zero on every coarse cell. -/
noncomputable def entropyGain (u p r : ℝ) : ℝ :=
  max (r - u) 0 - max (p - u) 0 - (r - p) * (if p ≤ u then 0 else 1)

theorem entropy_gain_nonneg (u p r : ℝ) : 0 ≤ entropyGain u p r := by
  unfold entropyGain
  split
  · rename_i h
    rw [max_eq_right (sub_nonpos.mpr h), mul_zero, sub_zero, sub_zero]
    exact le_max_right _ _
  · rename_i h
    rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h)), mul_one]
    linarith [le_max_left (r - u) (0 : ℝ)]

theorem entropy_step_pos {t : ℝ} (ht : 0 < t) : 0 < entropyStep t :=
  div_pos (lt_min ht zero_lt_one) (by norm_num)

/-- The grid contains at least t/(4h) consecutive indices whose
thresholds lie between r exp(-t) and r exp(-t/2). -/
theorem entropy_grid_block {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ n m : ℕ, t ≤ 4 * (m : ℝ) * entropyStep t ∧
      ∀ k ∈ Ico n (n + m), r * exp (-t) ≤ entropyGrid t k ∧
        entropyGrid t k ≤ r * exp (-(t/2)) := by
  let h := entropyStep t
  have hh : 0 < h := entropy_step_pos ht
  have hl : h ≤ t/4 := div_le_div_of_nonneg_right (min_le_left t 1) (by norm_num)
  let n := ⌈(t/2 - log r) / h⌉₊
  let m := ⌈(t/4) / h⌉₊
  have hn : t/2 - log r ≤ (n : ℝ) * h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
  have hn' : (n : ℝ) * h < t/2 - log r + h := by
    have h0 : 0 ≤ (t/2 - log r) / h :=
      div_nonneg (by linarith [log_nonpos hr.le hr']) hh.le
    have h1 : (n : ℝ) < (t/2 - log r) / h + 1 := Nat.ceil_lt_add_one h0
    have h2 := (lt_div_iff₀ hh).mp (show (n : ℝ) - 1 < (t/2 - log r) / h by linarith)
    linarith
  refine ⟨n,m,?_,?_⟩
  · have hm : t/4 ≤ (m : ℝ) * h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
    change t ≤ 4 * (m : ℝ) * h
    linarith
  intro k hk
  obtain ⟨hkn,hkm⟩ := mem_Ico.mp hk
  have hlow := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hkn) hh.le
  have hs : k - n < m := by omega
  have hhigh := (lt_div_iff₀ hh).mp (Nat.lt_ceil.mp hs)
  rw [Nat.cast_sub hkn] at hhigh
  have lo : log r + -t ≤ -(k : ℝ) * h := by linarith
  have hi : -(k : ℝ) * h ≤ log r + -(t/2) := by linarith
  simpa only [entropyGrid, exp_add, exp_log hr] using
    And.intro (exp_le_exp.mpr lo) (exp_le_exp.mpr hi)

theorem entropy_step_loss {t : ℝ} (ht : 0 < t) : entropyStep t ≤ 1 - exp (-(t/2)) := by
  have ha : entropyStep t ≤ t/4 := div_le_div_of_nonneg_right (min_le_left t 1) (by norm_num)
  have hb : entropyStep t ≤ 1/4 := div_le_div_of_nonneg_right (min_le_right t 1) (by norm_num)
  have hc : 1 + 2 * entropyStep t ≤ exp (t/2) := by linarith [add_one_le_exp (t/2)]
  rw [le_sub_comm, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  nlinarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ 1 - entropyStep t by linarith),
    mul_le_mul_of_nonneg_left hb (entropy_step_pos ht).le]

theorem entropy_grid_gain {t p r : ℝ} (ht : 0 < t) (hp : 0 ≤ p) (hr : r ≤ 1) :
    ∀ᶠ N : ℕ in atTop, t * (if exp t * p < r then r else 0) ≤
      4 * ∑ k ∈ range N, entropyGain (entropyGrid t k) p r := by
  split_ifs with h
  · have hr0 : 0 < r := lt_of_le_of_lt (mul_nonneg (exp_pos t).le hp) h
    obtain ⟨n,m,hm,hgrid⟩ := entropy_grid_block ht hr0 hr
    filter_upwards [eventually_ge_atTop (n+m)] with N hN
    have hs : Ico n (n + m) ⊆ range N := by
      intro k hk
      exact mem_range.mpr ((mem_Ico.mp hk).2.trans_le hN)
    have hsmall : p < r * exp (-t) := by
      rw [exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (exp_pos _), mul_comm]
      exact h
    calc
      _ ≤ 4 * ((m : ℝ) * (r * entropyStep t)) := by
        linarith [mul_le_mul_of_nonneg_right hm hr0.le]
      _ = 4 * ∑ _k ∈ Ico n (n + m), r * entropyStep t := by
        rw [sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
      _ ≤ 4 * ∑ k ∈ Ico n (n + m), entropyGain (entropyGrid t k) p r := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun k hk => ?_) (by norm_num)
        have hp' := (hsmall.trans_le (hgrid k hk).1).le
        rw [entropyGain, if_pos hp', max_eq_right (sub_nonpos.mpr hp'), mul_zero,
          sub_zero, sub_zero]
        apply le_trans _ (le_max_left _ _)
        linarith [mul_le_mul_of_nonneg_left (entropy_step_loss ht) hr0.le, (hgrid k hk).2]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => entropy_gain_nonneg _ _ _) (by norm_num)
  · exact Eventually.of_forall fun _ => by
      rw [mul_zero]
      exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => entropy_gain_nonneg _ _ _)


variable {Ω A I J : Type*} [Fintype Ω] [Fintype A] [Fintype I] [Fintype J]
  [DecidableEq A] [DecidableEq I] [DecidableEq J]

/-- Relative frequency of x in the fiber of F labeled i.
An unused label gives zero by the convention for real division. -/
noncomputable def entropyRelative (w : Ω → ℝ) (F : Ω → I) (X : Ω → A) (i : I) (x : A) : ℝ :=
  (∑ ω ∈ univ.filter (fun ω => F ω = i), if X ω = x then w ω else 0) /
    ∑ ω ∈ univ.filter (fun ω => F ω = i), w ω

/-- Summing the cell statistic with weight w ω over members ω of a
cell gives its total weight times the statistic. -/
noncomputable def entropyExcess (w : Ω → ℝ) (F : Ω → I) (X : Ω → A) (u : ℝ) : ℝ :=
  ∑ ω, ∑ x, w ω * max (entropyRelative w F X (F ω) x - u) 0

variable {w : Ω → ℝ} (hw : ∀ ω, 0 < w ω) (F : Ω → I) (X : Ω → A)

omit [Fintype I] in
include hw in
theorem entropy_fiber_pos (ω : Ω) : 0 < ∑ a ∈ univ.filter (fun a => F a = F ω), w a :=
  sum_pos (fun a _ => hw a) ⟨ω, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

omit [Fintype A] [Fintype I] in
include hw in
theorem entropy_relative_mem (ω : Ω) (x : A) :
    0 ≤ entropyRelative w F X (F ω) x ∧ entropyRelative w F X (F ω) x ≤ 1 := by
  have hd := entropy_fiber_pos hw F ω
  unfold entropyRelative
  constructor
  · exact div_nonneg (sum_nonneg fun a _ => by split <;> simp [(hw a).le]) hd.le
  · apply (div_le_one hd).mpr
    exact sum_le_sum fun a _ => by split <;> simp [(hw a).le]

include hw in
theorem entropy_sample (g : I → A → ℝ) :
    (∑ ω, ∑ x, w ω * (entropyRelative w F X (F ω) x * g (F ω) x)) =
      ∑ ω, w ω * g (F ω) (X ω) := by
  rw [← sum_fiberwise univ F, ← sum_fiberwise univ F (fun ω => w ω * g (F ω) (X ω))]
  refine sum_congr rfl fun i _ => ?_
  let s := univ.filter (fun ω => F ω = i)
  by_cases hs : s.Nonempty
  · have hd : (∑ a ∈ s, w a) ≠ 0 := (sum_pos (fun a _ => hw a) hs).ne'
    calc
      _ = ∑ a ∈ s, ∑ x, w a * (entropyRelative w F X i x * g i x) := by
        refine sum_congr rfl fun a ha => ?_
        rw [(mem_filter.mp ha).2]
      _ = ∑ x, (∑ a ∈ s, if X a = x then w a else 0) * g i x := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_mul, ← mul_assoc, entropyRelative, mul_div_cancel₀ _ hd]
      _ = ∑ a ∈ s, w a * g (F a) (X a) := by
        simp_rw [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun a ha => ?_
        rw [(mem_filter.mp ha).2]
        simp [ite_mul]
  · have he := not_nonempty_iff_eq_empty.mp hs
    unfold s at he
    rw [he, sum_empty, sum_empty]


include hw in
theorem entropy_excess_bounds (hw1 : ∑ ω, w ω = 1) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 1 - entropyExcess w F X u ∧
      1 - entropyExcess w F X u ≤ min 1 ((Fintype.card A : ℝ) * u) := by
  have htotal := entropy_sample hw F X (fun _ _ => 1)
  simp only [mul_one, hw1] at htotal
  have haux : 1 - entropyExcess w F X u =
      ∑ ω, ∑ x, w ω * min (entropyRelative w F X (F ω) x) u := by
    unfold entropyExcess
    rw [← htotal, ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sub]
    by_cases h : entropyRelative w F X (F ω) x ≤ u
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
    · rw [min_eq_right (le_of_not_ge h), max_eq_left (sub_nonneg.mpr (le_of_not_ge h)),
        sub_sub_cancel]
  refine ⟨?_, le_min ?_ ?_⟩
  · rw [haux]
    exact sum_nonneg fun ω _ => sum_nonneg fun x _ =>
      mul_nonneg (hw ω).le (le_min (entropy_relative_mem hw F X ω x).1 hu)
  · exact sub_le_self _ (sum_nonneg fun ω _ => sum_nonneg fun _ _ =>
      mul_nonneg (hw ω).le (le_max_right _ _))
  · rw [haux]
    calc
      _ ≤ ∑ ω, ∑ _x : A, w ω * u :=
        sum_le_sum fun ω _ => sum_le_sum fun _ _ =>
          mul_le_mul_of_nonneg_left (min_le_right _ _) (hw ω).le
      _ = _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← sum_mul, hw1, one_mul]

variable (π : I → J)

include hw in
theorem entropy_refinement_gain (u : ℝ) :
    entropyExcess w F X u - entropyExcess w (π ∘ F) X u =
      ∑ ω, ∑ x, w ω * entropyGain u (entropyRelative w (π ∘ F) X (π (F ω)) x)
        (entropyRelative w F X (F ω) x) := by
  let g (i : J) (x : A) : ℝ := if entropyRelative w (π ∘ F) X i x ≤ u then 0 else 1
  have hc := (entropy_sample hw F X (fun i => g (π i))).trans
    (entropy_sample hw (π ∘ F) X g).symm
  unfold entropyExcess
  simp only [Function.comp_apply] at hc ⊢
  conv_lhs =>
    rw [← sub_zero (∑ ω, ∑ x, w ω * max (entropyRelative w F X (F ω) x - u) 0 -
      ∑ ω, ∑ x, w ω * max (entropyRelative w (π ∘ F) X (π (F ω)) x - u) 0)]
    rhs
    rw [← sub_eq_zero.mpr hc]
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold entropyGain g
  ring

include hw in
theorem entropy_refinement_mono (u : ℝ) :
    entropyExcess w (π ∘ F) X u ≤ entropyExcess w F X u := by
  rw [← sub_nonneg, entropy_refinement_gain hw F X π]
  exact sum_nonneg fun ω _ => sum_nonneg fun _ _ =>
    mul_nonneg (hw ω).le (entropy_gain_nonneg _ _ _)

include hw in
theorem entropy_refinement_summable (hw1 : ∑ ω, w ω = 1) {t : ℝ} (ht : 0 < t) :
    Summable (fun k => entropyExcess w F X (entropyGrid t k) -
      entropyExcess w (π ∘ F) X (entropyGrid t k)) := by
  have hs : Summable (fun k => (Fintype.card A : ℝ) * entropyGrid t k) := by
    have h := summable_geometric_of_lt_one (exp_pos (-entropyStep t)).le
      (exp_lt_one_iff.mpr (neg_lt_zero.mpr (entropy_step_pos ht)))
    simp only [entropyGrid, neg_mul, ← mul_neg, exp_nat_mul]
    exact h.mul_left _
  refine Summable.of_nonneg_of_le (fun k => sub_nonneg.mpr
    (entropy_refinement_mono hw F X π _)) (fun k => ?_) hs
  have hf := entropy_excess_bounds hw F X hw1 (exp_pos (-(k : ℝ) * entropyStep t)).le
  have hp := entropy_excess_bounds hw (π ∘ F) X hw1 (exp_pos (-(k : ℝ) * entropyStep t)).le
  exact (sub_le_sub_right (sub_nonneg.mp hf.1) _).trans (hp.2.trans (min_le_right _ _))



include hw in
/-- Lemma 30.1. The event uses the observed value X ω in both cells.
The implied constant is four, independently of the record alphabets. -/
theorem entropy_refinement (hw1 : ∑ ω, w ω = 1) {t : ℝ} (ht : 0 < t) :
    t * (∑ ω, if exp t * entropyRelative w (π ∘ F) X (π (F ω)) (X ω) <
        entropyRelative w F X (F ω) (X ω) then w ω else 0) ≤
      4 * ∑' k, (entropyExcess w F X (entropyGrid t k) -
        entropyExcess w (π ∘ F) X (entropyGrid t k)) := by
  let p := entropyRelative w (π ∘ F) X
  let r := entropyRelative w F X
  let D (k : ℕ) (ω : Ω) (x : A) := entropyGain (entropyGrid t k)
    (p (π (F ω)) x) (r (F ω) x)
  have hg : ∀ᶠ N : ℕ in atTop, ∀ ω x,
      t * (if exp t * p (π (F ω)) x < r (F ω) x then r (F ω) x else 0) ≤
        4 * ∑ k ∈ range N, D k ω x := by
    refine eventually_all.mpr fun ω => eventually_all.mpr fun x => ?_
    exact entropy_grid_gain ht (entropy_relative_mem hw (π ∘ F) X ω x).1
      (entropy_relative_mem hw F X ω x).2
  obtain ⟨N,hN⟩ := hg.exists
  have hs := entropy_sample hw F X (fun i x => if exp t * p (π i) x < r i x then 1 else 0)
  have hs' : (∑ ω, ∑ x, w ω *
      (if exp t * p (π (F ω)) x < r (F ω) x then r (F ω) x else 0)) =
      ∑ ω, if exp t * p (π (F ω)) (X ω) < r (F ω) (X ω) then w ω else 0 := by
    simpa only [mul_ite, mul_one, mul_zero, r] using hs
  let Δ (k : ℕ) := entropyExcess w F X (entropyGrid t k) -
    entropyExcess w (π ∘ F) X (entropyGrid t k)
  change t * (∑ ω, if exp t * p (π (F ω)) (X ω) < r (F ω) (X ω) then w ω else 0) ≤
    4 * ∑' k, Δ k
  rw [← hs']
  calc
    _ ≤ 4 * ∑ ω, ∑ x, w ω * ∑ k ∈ range N, D k ω x := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun ω _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [mul_left_comm t, mul_left_comm (4 : ℝ) (w ω)]
      exact mul_le_mul_of_nonneg_left (hN ω x) (hw ω).le
    _ = 4 * ∑ k ∈ range N, Δ k := by
      congr 1
      simp only [mul_sum]
      trans ∑ ω, ∑ k ∈ range N, ∑ x, w ω * D k ω x
      · refine sum_congr rfl fun ω _ => ?_
        rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      exact (entropy_refinement_gain hw F X π _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((entropy_refinement_summable hw F X π hw1 ht).sum_le_tsum _
        fun _ _ => sub_nonneg.mpr (entropy_refinement_mono hw F X π _)) (by norm_num)


end Manin
