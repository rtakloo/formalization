import QuadraticTwists.DetectorWindow
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.PSeries

/-! # The strict triangle and its diagonal in the second detector moment -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint
open Sieve Finset Real Filter Topology

/-- The ordering variable has to separate the points of the window.
The summands themselves may have either sign. -/
theorem ordered_half (S : Finset ℕ) (t : ℕ → ℝ) (ht : Set.InjOn t ↑S)
    (f : ℕ → ℕ → ℝ) (hs : ∀ p r, f r p = f p r) :
    (∑ p ∈ S, ∑ r ∈ S, if t p < t r then f p r else 0) =
      ((∑ p ∈ S, ∑ r ∈ S, f p r) - ∑ p ∈ S, f p p) / 2 := by
  let g := fun p r => if t p < t r then f p r else 0
  have split (p : ℕ) (hp : p ∈ S) (r : ℕ) (hr : r ∈ S) :
      f p r = g p r + g r p + if p = r then f p p else 0 := by
    by_cases he : p = r
    · subst r; simp [g]
    have hne : t p ≠ t r := fun h => he (ht hp hr h)
    rcases lt_or_gt_of_ne hne with h|h
    · simp [g,h,not_lt.mpr h.le,he]
    · simp [g,h,not_lt.mpr h.le,he,hs p r]
  have eq : (∑ p ∈ S, ∑ r ∈ S, f p r) =
      (∑ p ∈ S, ∑ r ∈ S, g p r) + (∑ p ∈ S, ∑ r ∈ S, g r p) + ∑ p ∈ S, f p p := by
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [sum_congr rfl (split p hp),sum_add_distrib,sum_add_distrib,sum_ite_eq,if_pos hp]
  have flip : (∑ p ∈ S, ∑ r ∈ S, g r p) = ∑ p ∈ S, ∑ r ∈ S, g p r := sum_comm
  rw [flip] at eq
  unfold g at eq
  linarith only [eq]

theorem I1_bounds {X : ℝ} {p : ℕ} (hp : p ∈ I1 X) :
    p.Prime ∧ 1/2 < time X p ∧ time X p ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
  exact ⟨(mem_filter.mp h₁).2,by simpa using h₂⟩

theorem I1_lower {X : ℝ} (hX : 1 < X) {p : ℕ} (hp : p ∈ I1 X) : √X < p := by
  have hn : 0 < (p:ℝ) := by exact_mod_cast (I1_bounds hp).1.pos
  have hx := zero_lt_one.trans hX
  have hl := (I1_bounds hp).2.1
  rw [time,lt_div_iff₀ (log_pos hX)] at hl
  rw [← log_lt_log_iff (sqrt_pos_of_pos hx) hn,log_sqrt hx.le]
  linarith only [hl]

def triDiag (X : ℝ) (D E : Twist) :=
  ∑ p ∈ I1 X, wt D E p * wt D E p * (time X p + time X p - 1)^2

theorem tri_symmetry {X : ℝ} (hX : 1 < X) (D E : Twist) :
    triSum X D E = (rectSum X D E (I1 X) (I1 X) - triDiag X D E) / 2 := by
  refine ordered_half (I1 X) (time X) ?_
    (fun p r => wt D E p * wt D E r * (time X p + time X r - 1)^2) ?_
  · intro p hp r hr he
    have hpos (n : ℕ) (hn : n ∈ I1 X) : (n:ℝ) ∈ Set.Ioi (0:ℝ) :=
      Set.mem_Ioi.mpr (Nat.cast_pos.mpr (I1_bounds hn).1.pos)
    unfold time at he
    exact Nat.cast_injective (R := ℝ) (Real.log_injOn_pos (hpos p hp) (hpos r hr)
      ((div_left_inj' (log_pos hX).ne').mp he))
  · intro p r
    dsimp only
    rw [mul_comm (wt D E r),add_comm (time X r)]

theorem wt_abs (D E : Twist) (p : ℕ) : |wt D E p| ≤ 1 / (p:ℝ) := by
  have h (T : Twist) : |(T.value p).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (T.χ.norm_le_one _)
  rw [wt,alpha,alpha,div_mul_div_comm,← sq,Real.sq_sqrt (Nat.cast_nonneg _),
    abs_div,abs_of_nonneg (Nat.cast_nonneg p : (0:ℝ) ≤ p),abs_mul]
  exact div_le_div_of_nonneg_right (mul_le_one₀ (h D) (abs_nonneg _) (h E)) (Nat.cast_nonneg _)

theorem triDiag_bound (X : ℝ) (D E : Twist) :
    |triDiag X D E| ≤ ∑ p ∈ I1 X, 1 / (p:ℝ)^2 := by
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun p hp => ?_
  obtain ⟨_,hlo,hhi⟩ := I1_bounds hp
  have ht : |time X p + time X p - 1| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [abs_mul,abs_mul,abs_pow,← sq]
  refine (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)).trans ?_
  simpa only [div_pow,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (wt_abs D E p) 2

theorem triDiag_limit (D E : Twist) : Tendsto (fun X : ℝ => triDiag X D E) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)) ε hε
  have hs : ∀ᶠ X : ℝ in atTop, ∀ p ∈ S, (p:ℝ) ≤ √X := by
    apply (eventually_all_finset S).mpr
    intro p _
    simp only [sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).eventually (eventually_ge_atTop _)
  filter_upwards [hs,eventually_gt_atTop 1] with X hX hx
  have hd : Disjoint (I1 X) S :=
    disjoint_left.mpr fun p hp h => not_le.mpr (I1_lower hx hp) (hX p h)
  rw [Real.dist_eq,sub_zero]
  apply (triDiag_bound X D E).trans_lt
  simpa only [Real.norm_eq_abs] using (le_abs_self _).trans_lt
    (show |∑ p ∈ I1 X, 1 / (p:ℝ)^2| < ε by simpa only [Real.norm_eq_abs] using hS _ hd)

theorem tri_limit (D E : Twist) :
    Tendsto (fun X : ℝ => triSum X D E - rectSum X D E (I1 X) (I1 X)/2) atTop (𝓝 0) := by
  have ht := (triDiag_limit D E).neg.div_const 2
  rw [neg_zero,zero_div] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 1] with X hX
  rw [tri_symmetry hX]
  ring

end QuadraticTwists.Arithmetic.Joint
