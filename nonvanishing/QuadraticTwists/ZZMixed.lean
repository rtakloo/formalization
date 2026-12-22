import QuadraticTwists.ZZBase

/-! # Stability of the mixed coefficients in §21.1

No smoothness at the right endpoint is needed in the finite decomposition.
The common squarefree index retains the endpoint itself. An upper bound
uniform in the two translations then survives summation over every
configuration of a fixed pair of derivative orders. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve TraceError Filter Topology Finset Real Squarefree Typical HarmonicBox
open QuadraticTwists.Leibniz
open scoped Classical ContDiff

/-- The two profiles at a common index with two sets of primes inserted:
both cutoff discrepancies are removed exactly, and what remains is the
common cutoff with the two tests at their own shifts. -/
theorem pair_profiles_past (I : Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a) {g f : ℝ → ℝ}
    (hg : ∀ x, a < x → g x = 0) (hf : ∀ x, a < x → f x = 0) {S Tu Tv : Finset (boxAt I P a).Place}
    (hTu : Tu ⊆ S) (hTv : Tv ⊆ S)
    {D : Divisor (boxAt I P a).Place} (hD : ∀ j ∈ S, D j = false) :
    profileOf (boxAt I P a) (extension a g) (flipSet (boxAt I P a) Tu D) *
        profileOf (boxAt I P a) (extension a f) (flipSet (boxAt I P a) Tv D)
      = Squarefree.cut (boxAt I P a).p (boxAt I P a).X D *
        (g ((∑ j ∈ Tu, coordLog I j.val) + log (index (boxAt I P a).p D) / T I) *
          f ((∑ j ∈ Tv, coordLog I j.val) + log (index (boxAt I P a).p D) / T I)) := by
  have hDu : ∀ j ∈ Tu, D j = false := fun j hj => hD j (hTu hj)
  have hDv : ∀ j ∈ Tv, D j = false := fun j hj => hD j (hTv hj)
  have hcu := cut_flipSet_past (boxAt I P a) hg (log_boxAt I P a) (boxX_pos I P a) Tu hDu
  have hcv := cut_flipSet_past (boxAt I P a) hf (log_boxAt I P a) (boxX_pos I P a) Tv hDv
  rw [boxAt_J] at hcu hcv
  rw [profile_flipSet I P ha g Tu hDu, profile_flipSet I P ha f Tv hDv, hcu, hcv]
  linear_combination (g ((∑ j ∈ Tu, coordLog I j.val) + log (index (boxAt I P a).p D) / T I) *
    f ((∑ j ∈ Tv, coordLog I j.val) + log (index (boxAt I P a).p D) / T I)) *
      cut_idem (boxAt I P a) D

set_option maxHeartbeats 1600000 in
/-- The exact expansion of the mixed Taylor coefficient of (21.5): the
places carrying derivatives are split between the two indices, the rest
form a common squarefree index, and what is left of the index sum is the
common evaluation of the two shifted tests, minus the correction from the
indices that already meet those places. -/
theorem mixed_exact_past (I : Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a) {g f : ℝ → ℝ}
    (hg : ∀ x, a < x → g x = 0) (hf : ∀ x, a < x → f x = 0) (M N : ℕ) :
    pairFunctional (boxAt I P a) (extension a g) (extension a f) (DiffTrace.power M N)
      = (-1:ℝ)^(M+N) *
        ∑ c : Fin M → (boxAt I P a).Place, ∑ e : Fin N → (boxAt I P a).Place,
          ∑ Tu ∈ (jointSupport (boxAt I P a) c e).powerset,
          ∑ Tv ∈ (jointSupport (boxAt I P a) c e).powerset,
            (∏ j ∈ jointSupport (boxAt I P a) c e,
                blockVal (coordLog I j.val) ((boxAt I P a).p j)
                  (multi c j) (multi e j) (decide (j ∈ Tu)) (decide (j ∈ Tv))) *
              ((commonAtoms (boxAt I P a)).eval (fun x =>
                  g ((∑ j ∈ Tu, coordLog I j.val) + x) * f ((∑ j ∈ Tv, coordLog I j.val) + x))
                - corrPairSet (boxAt I P a) g f (∑ j ∈ Tu, coordLog I j.val)
                    (∑ j ∈ Tv, coordLog I j.val) (jointSupport (boxAt I P a) c e)) := by
  set B := boxAt I P a with hB
  rw [pair_power_tuples B (extension a g) (extension a f) M N]
  congr 1
  have hrw : ∀ k : Divisor B.Place × Divisor B.Place,
      profileOf B (extension a g) k.1 * profileOf B (extension a f) k.2 /
          (factor B.J B.P * T B.J) *
        (∑ c : Fin M → B.Place, ∑ e : Fin N → B.Place,
          ∏ j, blockVal (coordLog B.J j.val) (B.p j) (multi c j) (multi e j) (k.1 j) (k.2 j))
      = ∑ c : Fin M → B.Place, ∑ e : Fin N → B.Place,
          (profileOf B (extension a g) k.1 * profileOf B (extension a f) k.2 *
            ∏ j, blockVal (coordLog B.J j.val) (B.p j) (multi c j) (multi e j) (k.1 j) (k.2 j))
            / (factor B.J B.P * T B.J) := by
    intro k
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  refine Eq.trans (Finset.sum_congr rfl fun k _ => hrw k) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  set S := jointSupport B c e with hS0
  have hS : ∀ j, j ∉ S → multi c j = 0 ∧ multi e j = 0 :=
    fun j hj => not_mem_jointSupport B c e hj
  rw [← Finset.sum_div, pair_decompose B (fun j => multi c j) (fun j => multi e j) S hS
    (profileOf B (extension a g)) (profileOf B (extension a f)), Finset.sum_div]
  refine Finset.sum_congr rfl fun Tu hTu => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun Tv hTv => ?_
  have hTuS : Tu ⊆ S := Finset.mem_powerset.mp hTu
  have hTvS : Tv ⊆ S := Finset.mem_powerset.mp hTv
  have hterm : ∀ D : Divisor B.Place,
      (if ∀ j, j ∈ S → D j = false then
        (∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j) (multi c j) (multi e j)
            (decide (j ∈ Tu)) (decide (j ∈ Tv))) *
          (Squarefree.weight B.p D *
            (profileOf B (extension a g) (flipSet B Tu D) *
              profileOf B (extension a f) (flipSet B Tv D)))
       else 0)
      = (∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j) (multi c j) (multi e j)
            (decide (j ∈ Tu)) (decide (j ∈ Tv))) *
        (if ∀ j, j ∈ S → D j = false then
          Squarefree.weight B.p D *
            (Squarefree.cut B.p B.X D *
              (g ((∑ j ∈ Tu, coordLog I j.val) + log (index B.p D) / T I) *
                f ((∑ j ∈ Tv, coordLog I j.val) + log (index B.p D) / T I)))
         else 0) := by
    intro D
    by_cases hD : ∀ j, j ∈ S → D j = false
    · rw [if_pos hD, if_pos hD, pair_profiles_past I P ha hg hf hTuS hTvS hD]
    · rw [if_neg hD, if_neg hD, mul_zero]
  have hnum : (∑ D : Divisor B.Place,
      (if ∀ j, j ∈ S → D j = false then
        (∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j) (multi c j) (multi e j)
            (decide (j ∈ Tu)) (decide (j ∈ Tv))) *
          (Squarefree.weight B.p D *
            (profileOf B (extension a g) (flipSet B Tu D) *
              profileOf B (extension a f) (flipSet B Tv D)))
       else 0))
      = (∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j) (multi c j) (multi e j)
            (decide (j ∈ Tu)) (decide (j ∈ Tv))) *
        ∑ D : Divisor B.Place,
          (if ∀ j, j ∈ S → D j = false then
            Squarefree.weight B.p D *
              (Squarefree.cut B.p B.X D *
                (g ((∑ j ∈ Tu, coordLog I j.val) + log (index B.p D) / T I) *
                  f ((∑ j ∈ Tv, coordLog I j.val) + log (index B.p D) / T I)))
           else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun D _ => hterm D
  refine Eq.trans (congrArg (fun z => z / (factor B.J B.P * T B.J)) hnum) ?_
  dsimp only
  rw [mul_div_assoc]
  exact congrArg (fun z => _ * z) (inner_div_pair B g f (∑ j ∈ Tu, coordLog I j.val)
    (∑ j ∈ Tv, coordLog I j.val) S)

variable (B : Box)

/-- At each common divisor the correction either deletes that divisor
or leaves its positive weight unchanged. This remains true for a
difference of products. -/
theorem inner_pair_diff_le (g g' f f' : ℝ → ℝ) (u v : ℝ) (S : Finset B.Place) :
    |((commonAtoms B).eval (fun x => g (u+x)*f (v+x)) - corrPairSet B g f u v S) -
      ((commonAtoms B).eval (fun x => g' (u+x)*f' (v+x)) - corrPairSet B g' f' u v S)| ≤
    (commonAtoms B).eval (fun x => |g (u+x)*f (v+x)-g' (u+x)*f' (v+x)|) := by
  simp only [commonAtoms_eval, corrPairSet, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  have hweight : 0 ≤ Squarefree.weight B.p c * Squarefree.cut B.p B.X c / (B.c*T B.J) :=
    div_nonneg (mul_nonneg (weight_nonneg B c) (cut_nonneg B c)) (Bc_nonneg B)
  by_cases hc : ∀ j ∈ S, c j = false
  · rw [if_pos hc, if_pos hc, sub_zero, sub_zero, ← mul_sub, abs_mul, abs_of_nonneg hweight]
  · rw [if_neg hc, if_neg hc, sub_self, sub_self, sub_self, abs_zero]
    exact mul_nonneg hweight (abs_nonneg _)

/-- Summing the absolute local factors over the two subsets costs at
most four choices for each place in the joint support. -/
theorem subset_pair_diff_le {m n : ℕ} (c : Fin m → B.Place) (e : Fin n → B.Place)
    (Φ Ψ : ℝ → ℝ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ u v, 0 ≤ u → 0 ≤ v → |Φ u v - Ψ u v| ≤ ε) :
    |(∑ Tu ∈ (jointSupport B c e).powerset, ∑ Tv ∈ (jointSupport B c e).powerset,
       (∏ j ∈ jointSupport B c e, blockVal (coordLog B.J j.val) (B.p j)
          (multi c j) (multi e j) (decide (j ∈ Tu)) (decide (j ∈ Tv))) *
          Φ (∑ j ∈ Tu, coordLog B.J j.val) (∑ j ∈ Tv, coordLog B.J j.val)) -
     (∑ Tu ∈ (jointSupport B c e).powerset, ∑ Tv ∈ (jointSupport B c e).powerset,
       (∏ j ∈ jointSupport B c e, blockVal (coordLog B.J j.val) (B.p j)
          (multi c j) (multi e j) (decide (j ∈ Tu)) (decide (j ∈ Tv))) *
          Ψ (∑ j ∈ Tu, coordLog B.J j.val) (∑ j ∈ Tv, coordLog B.J j.val))| ≤
        (4^(m+n) * 8^(m+n) * |pureProd B (Fin.append c e)|) * ε := by
  set S := jointSupport B c e with hS
  rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_sub_distrib]
  have hcard : ((S.powerset ×ˢ S.powerset).card : ℝ) ≤ 4^(m+n) := by
    have hsc : S.card ≤ m+n := by
      rw [hS, show jointSupport B c e = support B (Fin.append c e) from
        (support_append B c e).symm]
      exact support_card_le B (Fin.append c e)
    have hc : (S.powerset ×ˢ S.powerset).card ≤ 4^(m+n) := by
      calc (S.powerset ×ˢ S.powerset).card = 2^S.card * 2^S.card := by
            rw [Finset.card_product, Finset.card_powerset]
        _ = 4^S.card := by rw [← mul_pow]; norm_num
        _ ≤ 4^(m+n) := Nat.pow_le_pow_right (by norm_num) hsc
    exact_mod_cast hc
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _ ∈ S.powerset ×ˢ S.powerset,
    (8^(m+n) * |pureProd B (Fin.append c e)|) * ε) ?_ ?_
  · refine Finset.sum_le_sum fun q _ => ?_
    rw [← mul_sub, abs_mul]
    have hb : |∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j)
        (multi c j) (multi e j) (decide (j ∈ q.1)) (decide (j ∈ q.2))|
          ≤ 8^(m+n) * |pureProd B (Fin.append c e)| :=
      (block_prod_bound B (multi c) (multi e) S (jointSupport_mult B c e) _ _).trans
        (block_weight_le B c e)
    exact mul_le_mul hb (h _ _ (Finset.sum_nonneg fun j _ => coordLog_place_nonneg B j)
      (Finset.sum_nonneg fun j _ => coordLog_place_nonneg B j)) (abs_nonneg _) (by positivity)
  · rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity :
      0 ≤ (8^(m+n) * |pureProd B (Fin.append c e)|) * ε)).trans_eq ?_
    ring

set_option maxHeartbeats 1000000 in
/-- Finite comparison. Concatenation of the two tuples of derivative
places turns the remaining positive sum into a single absolute weight. -/
theorem mixed_strip_finite (I : Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a)
    (m n : ℕ) {w : ℝ} (hw : 0 ≤ w)
    (hlev : ∀ i, i ≤ m+n → (∑ j : (boxAt I P a).Place,
      coordLog I j.val ^ (i+1) / ((boxAt I P a).p j - 1)) ≤ w)
    (g g' f f' : ℝ → ℝ)
    (hg : ∀ x, a < x → g x = 0) (hg' : ∀ x, a < x → g' x = 0)
    (hf : ∀ x, a < x → f x = 0) (hf' : ∀ x, a < x → f' x = 0)
    (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      (commonAtoms (boxAt I P a)).eval (fun x => |g (u+x)*f (v+x)-g' (u+x)*f' (v+x)|) ≤ ε) :
    |pairFunctional (boxAt I P a) (extension a g) (extension a f) (DiffTrace.power m n) -
     pairFunctional (boxAt I P a) (extension a g') (extension a f') (DiffTrace.power m n)| ≤
      (4^(m+n) * 8^(m+n) * absWeightBound w (m+n)) * ε := by
  rw [mixed_exact_past I P ha hg hf, mixed_exact_past I P ha hg' hf',
    ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  let A := boxAt I P a
  let Φ (p q : ℝ → ℝ) (S : Finset A.Place) (u v : ℝ) :=
    (commonAtoms A).eval (fun x => p (u+x)*q (v+x)) - corrPairSet A p q u v S
  have hΦ : ∀ (S : Finset A.Place) (u v : ℝ), 0 ≤ u → 0 ≤ v →
      |Φ g f S u v - Φ g' f' S u v| ≤ ε :=
    fun S u v hu hv => (inner_pair_diff_le A g g' f f' u v S).trans (h u v hu hv)
  have hW := pure_abs_sum_le' A hw (m+n) hlev
  rw [sum_append (B := A) (m := m) (n := n) (F := fun t => |pureProd A t|),
    Fintype.sum_prod_type] at hW
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hW (by positivity : (0:ℝ) ≤ 4^(m+n) * 8^(m+n))) hε)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  exact subset_pair_diff_le A c e (Φ g f (jointSupport A c e)) (Φ g' f' (jointSupport A c e))
    hε (hΦ (jointSupport A c e))

/-- A uniform bound for the effect of a profile change on a mixed Taylor
coefficient. Both the constant and the threshold precede the choice of
the four profiles and the error bound. This allows arbitrary values of
the original profiles at the endpoint. -/
theorem mixed_strip_bound (J : ℕ → Instance) (P : Finset ℕ) {δ M a : ℝ}
    (E : PrimeEstimates) (hd : 0 ≤ δ) (hm : 0 < M)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (ha : 0 < a) (m n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in atTop, ∀ (g g' f f' : ℝ → ℝ),
      (∀ x, a < x → g x = 0) → (∀ x, a < x → g' x = 0) →
      (∀ x, a < x → f x = 0) → (∀ x, a < x → f' x = 0) →
      ∀ ε : ℝ, 0 ≤ ε → (∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
        (commonAtoms (boxAt (J k) P a)).eval
          (fun x => |g (u+x)*f (v+x)-g' (u+x)*f' (v+x)|) ≤ ε) →
      |pairFunctional (boxAt (J k) P a) (extension a g) (extension a f) (DiffTrace.power m n) -
       pairFunctional (boxAt (J k) P a) (extension a g') (extension a f') (DiffTrace.power m n)| ≤
        D * ε := by
  let w := (a+1)^(m+n+1)
  have hw0 : 0 ≤ w := by unfold w; positivity
  have hlev : ∀ᶠ k in atTop, ∀ i ∈ Finset.range (m+n+1),
      (∑ j : (boxAt (J k) P a).Place,
        coordLog (J k) j.val ^ (i+1) / ((boxAt (J k) P a).p j - 1)) ≤ w := by
    refine (Filter.eventually_all_finset _).mpr fun i hi => ?_
    filter_upwards [prime_weight_bound J P E hd hm hw hq ha i] with k hk
    have hmn : i ≤ m+n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : a^i ≤ (a+1)^(m+n) :=
      (pow_le_pow_left₀ ha.le (by linarith : a ≤ a+1) i).trans
        (pow_le_pow_right₀ (by linarith : 1 ≤ a+1) hmn)
    unfold w
    rw [pow_succ (a+1)]
    exact hk.trans (mul_le_mul_of_nonneg_right hpow (by linarith))
  have hweight := absWeightBound_nonneg hw0 (m+n)
  refine ⟨4^(m+n) * 8^(m+n) * absWeightBound w (m+n) + 1, by positivity, ?_⟩
  filter_upwards [hlev] with k hk
  intro g g' f f' hg hg' hf hf' ε hε h
  exact (mixed_strip_finite (J k) P ha m n hw0
    (fun i hi => hk i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
    g g' f f' hg hg' hf hf' ε hε h).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε)

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
