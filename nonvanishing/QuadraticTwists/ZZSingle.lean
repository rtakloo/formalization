import QuadraticTwists.ZZBase

noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve Filter Topology Finset Real Squarefree Typical HarmonicBox
open scoped Classical ContDiff

set_option maxHeartbeats 1600000 in
/-- The single coefficient expansion requires only zero values strictly beyond a. -/
theorem inner_shifted_past (I : Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg : ∀ x, a < x → g x = 0) {n : ℕ} (t : Fin n → (boxAt I P a).Place) :
    (∑ d : Divisor (boxAt I P a).Place,
        profileOf (boxAt I P a) (extension a g) d *
          ((∏ j : (boxAt I P a).Place, if mult (boxAt I P a) t j = 0 then 1 else
              (if d j then -(coordLog I j.val ^ mult (boxAt I P a) t j /
                ((boxAt I P a).p j - 1)) else 0)) *
            Squarefree.weight (boxAt I P a).p
              (fun j => d j && decide (mult (boxAt I P a) t j = 0)))) =
      (∏ j ∈ support (boxAt I P a) t,
          -(coordLog I j.val ^ mult (boxAt I P a) t j / ((boxAt I P a).p j - 1))) *
        ∑ c : Divisor (boxAt I P a).Place,
          (if ∀ j ∈ support (boxAt I P a) t, ¬ c j then
            Squarefree.weight (boxAt I P a).p c *
              (Squarefree.cut (boxAt I P a).p (boxAt I P a).X c *
                g ((∑ j ∈ support (boxAt I P a) t, coordLog I j.val) +
                  log (index (boxAt I P a).p c) / T I)) else 0) := by
  have hterm : ∀ d : Divisor (boxAt I P a).Place,
      profileOf (boxAt I P a) (extension a g) d *
          ((∏ j : (boxAt I P a).Place, if mult (boxAt I P a) t j = 0 then 1 else
              (if d j then -(coordLog I j.val ^ mult (boxAt I P a) t j /
                ((boxAt I P a).p j - 1)) else 0)) *
            Squarefree.weight (boxAt I P a).p
              (fun j => d j && decide (mult (boxAt I P a) t j = 0)))
        = (∏ j ∈ support (boxAt I P a) t,
              -(coordLog I j.val ^ mult (boxAt I P a) t j / ((boxAt I P a).p j - 1))) *
          (if ∀ j ∈ support (boxAt I P a) t, d j then
            profileOf (boxAt I P a) (extension a g) d *
              Squarefree.weight (boxAt I P a).p
                (fun j => d j && decide (mult (boxAt I P a) t j = 0)) else 0) := by
    intro d
    have h := gate_prod (boxAt I P a) t d
    rw [boxAt_J] at h
    rw [h]
    by_cases hd : ∀ j ∈ support (boxAt I P a) t, d j
    · rw [if_pos hd, if_pos hd]; ring
    · rw [if_neg hd, if_neg hd]; ring
  rw [sum_congr rfl fun d _ => hterm d, ← Finset.mul_sum,
    sum_flipSet (boxAt I P a) (support (boxAt I P a) t)
      (fun d => profileOf (boxAt I P a) (extension a g) d *
        Squarefree.weight (boxAt I P a).p
          (fun j => d j && decide (mult (boxAt I P a) t j = 0)))]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  by_cases hq : ∀ j ∈ support (boxAt I P a) t, ¬ c j
  · have hc : ∀ j ∈ support (boxAt I P a) t, c j = false := fun j hj => by
      simpa using hq j hj
    have hcut := cut_flipSet_past (boxAt I P a) hg (log_boxAt I P a) (boxX_pos I P a)
      (support (boxAt I P a) t) hc
    rw [boxAt_J] at hcut
    rw [if_pos hq, if_pos hq, drop_flipSet (boxAt I P a) t hc,
      profile_flipSet I P ha g _ hc, hcut]
    ring
  · rw [if_neg hq, if_neg hq]

set_option maxHeartbeats 1600000 in
theorem moment_shifted_past (I : Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg : ∀ x, a < x → g x = 0) (n : ℕ) :
    singleMoment (boxAt I P a) (extension a g) n =
      ∑ t : Fin n → (boxAt I P a).Place,
        (∏ j ∈ support (boxAt I P a) t,
            -(coordLog I j.val ^ mult (boxAt I P a) t j / ((boxAt I P a).p j - 1))) *
          ((commonAtoms (boxAt I P a)).eval
              (fun x => g ((∑ j ∈ support (boxAt I P a) t, coordLog I j.val) + x))
            - corrSet (boxAt I P a) g
                (∑ j ∈ support (boxAt I P a) t, coordLog I j.val)
                (support (boxAt I P a) t)) := by
  rw [moment_exact]
  simp only [boxAt_J]
  refine sum_congr rfl fun t _ => ?_
  have hdiv := inner_div_set (boxAt I P a) g
    (∑ j ∈ support (boxAt I P a) t, coordLog I j.val) (support (boxAt I P a) t)
  rw [boxAt_J] at hdiv
  rw [inner_shifted_past I P ha hg t, mul_div_assoc, hdiv]

/-- Restriction to common indices avoiding the support is a contraction
for the translated absolute error. -/
theorem single_restrict_le (B : Box) (S : Finset B.Place) (u : ℝ) (g g' : ℝ → ℝ) :
    |((commonAtoms B).eval (fun x => g (u+x)) - corrSet B g u S) -
     ((commonAtoms B).eval (fun x => g' (u+x)) - corrSet B g' u S)| ≤
       (commonAtoms B).eval (fun x => |g (u+x) - g' (u+x)|) := by
  simp only [commonAtoms_eval,corrSet,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
  have hw := div_nonneg (mul_nonneg (weight_nonneg B c) (cut_nonneg B c)) (Bc_nonneg B)
  by_cases hc : ∀ j ∈ S, ¬ c j
  · simp only [if_pos hc,sub_zero,← mul_sub,abs_mul,abs_of_nonneg hw,le_refl]
  · simp only [if_neg hc,sub_self,abs_zero]
    exact mul_nonneg hw (abs_nonneg _)

/-- A bound independent of the profiles and of the size of the shift. -/
theorem single_strip_bound (J : ℕ → Instance) (P : Finset ℕ) {δ M a : ℝ}
    (E : PrimeEstimates) (hd : 0 ≤ δ) (hm : 0 < M) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) (ha : 0 < a) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in atTop, ∀ (g g' : ℝ → ℝ),
      (∀ x, a < x → g x = 0) → (∀ x, a < x → g' x = 0) →
      ∀ ε : ℝ, 0 ≤ ε → (∀ u : ℝ, 0 ≤ u →
        (commonAtoms (boxAt (J k) P a)).eval (fun x => |g (u+x)-g' (u+x)|) ≤ ε) →
      |singleMoment (boxAt (J k) P a) (extension a g) n -
       singleMoment (boxAt (J k) P a) (extension a g') n| ≤ D * ε := by
  let W := (a^n+1)*(a+1)
  have hW : 0 ≤ W := by unfold W; positivity
  refine ⟨absWeightBound W n + 1, add_pos_of_nonneg_of_pos (absWeightBound_nonneg hW _) one_pos, ?_⟩
  have hlev : ∀ᶠ k in atTop, ∀ m ∈ Finset.range (n+1),
        (∑ j : (boxAt (J k) P a).Place,
          coordLog (J k) j.val ^ (m+1) / ((boxAt (J k) P a).p j - 1))
            ≤ (a^n+1)*(a+1) := by
      refine (Filter.eventually_all_finset _).mpr fun m hmem => ?_
      filter_upwards [prime_weight_bound J P E hd hm hw hq ha m] with k hk
      refine hk.trans ?_
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)
      have h3 : (0:ℝ) ≤ a^n := pow_nonneg ha.le n
      have hpow : a^m ≤ a^n + 1 := by
        rcases le_or_lt 1 a with h1 | h1
        · have := pow_le_pow_right₀ h1 hmn
          linarith
        · have h2 : a^m ≤ 1 := pow_le_one₀ ha.le h1.le
          linarith
      exact mul_le_mul_of_nonneg_right hpow (by linarith [ha.le])
  filter_upwards [hlev] with k hklev
  intro g g' hg hg' ε he hε
  let B := boxAt (J k) P a
  have hb := pure_abs_sum_le' B hW n
    (fun m hmn => hklev m (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)))
  rw [moment_shifted_past _ _ ha hg, moment_shifted_past _ _ ha hg',← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (hb.trans (le_add_of_nonneg_right zero_le_one)) he))
  rw [Finset.sum_mul]
  refine sum_le_sum fun t _ => ?_
  rw [← mul_sub, abs_mul]
  have hprod : |∏ j ∈ support B t, -(coordLog (J k) j.val ^ mult B t j / (B.p j - 1))| =
      |pureProd B t| := by
    simp only [pureProd, Finset.abs_prod,abs_neg,abs_div,abs_pow,mult_eq_multi, B,boxAt_J]
  rw [hprod]
  exact mul_le_mul_of_nonneg_left ((single_restrict_le B _ _ _ _).trans
    (hε _ (sum_nonneg fun j _ => coordLog_nonneg (J k) P a j))) (abs_nonneg _)

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
