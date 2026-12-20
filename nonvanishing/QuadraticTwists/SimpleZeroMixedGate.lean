import QuadraticTwists.SimpleZeroMixedTuples
import QuadraticTwists.SimpleZeroPrimeSum

/-! §21.1, (21.5). The gate of the mixed coefficient.

At a place carrying no derivative the off-diagonal blocks vanish and the
diagonal block is the squarefree mass, so those places lie in both
indices or in neither: they form the common squarefree index of the
manuscript. At a place carrying a derivative the block with the place in
neither index vanishes, so every such place lies in at least one of the
two indices. These two statements are the mixed analogue of `gate_prod`
and `localFactor_prod`. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve TraceError Filter Topology Finset Real Squarefree Typical HarmonicBox
open QuadraticTwists.Leibniz
open scoped Classical ContDiff

/-- The multiplicity of a place in a tuple, as counted in (21.4) and in
the Leibniz expansion of (21.5), is the same count. -/
theorem mult_eq_multi (B : Box) {n : ℕ} (t : Fin n → B.Place) (j : B.Place) :
    mult B t j = multi t j := rfl

/-- Splitting a squarefree index into its part inside a set of places and
its part outside. -/
theorem split_divisor {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (F : Divisor ι → ℝ) :
    ∑ u : Divisor ι, F u
      = ∑ q : Divisor ι × Divisor ι,
          (if (∀ j, j ∉ S → q.1 j = false) ∧ (∀ j, j ∈ S → q.2 j = false) then
            F (fun j => if j ∈ S then q.1 j else q.2 j) else 0) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij'
    (fun u => ((fun j => if j ∈ S then u j else false),
               (fun j => if j ∈ S then false else u j)))
    (fun q => fun j => if j ∈ S then q.1 j else q.2 j) ?_ ?_ ?_ ?_ ?_
  · intro u _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun j hj => by simp [hj], fun j hj => by simp [hj]⟩
  · intro q _
    exact Finset.mem_univ _
  · intro u _
    funext j
    by_cases hj : j ∈ S <;> simp [hj]
  · intro q hq
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hq).2
    refine Prod.ext_iff.mpr ⟨funext fun j => ?_, funext fun j => ?_⟩
    · by_cases hj : j ∈ S
      · simp [hj]
      · simp [hj, h1 j hj]
    · by_cases hj : j ∈ S
      · simp [hj, h2 j hj]
      · simp [hj]
  · intro u _
    refine congrArg F (funext fun j => ?_)
    by_cases hj : j ∈ S <;> simp [hj]

variable (B : Box)

/-- The product over the places splits into the places carrying a
derivative and the rest. -/
theorem block_split (A C : B.Place → ℕ) (S : Finset B.Place) (u v : Divisor B.Place) :
    (∏ j, blockVal (coordLog B.J j.val) (B.p j) (A j) (C j) (u j) (v j))
      = (∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j) (A j) (C j) (u j) (v j)) *
        ∏ j, (if j ∈ S then (1:ℝ)
          else blockVal (coordLog B.J j.val) (B.p j) (A j) (C j) (u j) (v j)) := by
  have h1 : (∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j) (A j) (C j) (u j) (v j))
      = ∏ j, (if j ∈ S then blockVal (coordLog B.J j.val) (B.p j) (A j) (C j) (u j) (v j)
          else 1) := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [h1, ← Finset.prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ S <;> simp [hj]

/-- Off the places carrying a derivative the two indices agree, and the
product is the ordinary squarefree weight of the common part. -/
theorem block_off (A C : B.Place → ℕ) (S : Finset B.Place)
    (hS : ∀ j, j ∉ S → A j = 0 ∧ C j = 0) (u v : Divisor B.Place) :
    (∏ j, (if j ∈ S then (1:ℝ)
        else blockVal (coordLog B.J j.val) (B.p j) (A j) (C j) (u j) (v j)))
      = if ∀ j, j ∉ S → u j = v j then
          Squarefree.weight B.p (fun j => u j && !decide (j ∈ S)) else 0 := by
  by_cases h : ∀ j, j ∉ S → u j = v j
  · rw [if_pos h, Squarefree.weight]
    refine prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ S
    · simp [hj, Squarefree.mass]
    · obtain ⟨ha, hc⟩ := hS j hj
      rw [if_neg hj, ha, hc, ← h j hj]
      cases hu : u j
      · simp [hj, hu, blockVal_none_zero, Squarefree.mass]
      · rw [blockVal_both_zero (B.prime_gt j).ne']
        simp [hj, hu, Squarefree.mass]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨j, hj, hne⟩ := h
    refine prod_eq_zero (mem_univ j) ?_
    obtain ⟨ha, hc⟩ := hS j hj
    rw [if_neg hj, ha, hc]
    cases hu : u j <;> cases hv : v j
    · exact absurd (hu.trans hv.symm) hne
    · exact blockVal_right_zero _ _
    · exact blockVal_left_zero _ _
    · exact absurd (hu.trans hv.symm) hne

/-- A place carrying a derivative and lying in neither index kills the
whole product. -/
theorem block_gate (A C : B.Place → ℕ) (S : Finset B.Place)
    (hS : ∀ j ∈ S, ¬(A j = 0 ∧ C j = 0)) (u v : Divisor B.Place)
    (h : ¬ ∀ j ∈ S, u j = true ∨ v j = true) :
    (∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j) (A j) (C j) (u j) (v j)) = 0 := by
  push_neg at h
  obtain ⟨j, hj, hu, hv⟩ := h
  refine prod_eq_zero hj ?_
  have hu' : u j = false := by simpa using hu
  have hv' : v j = false := by simpa using hv
  rw [hu', hv']
  exact blockVal_none _ _ (hS j hj)

/-- A squarefree index agreeing with a given one away from a set of
places is determined by its part inside that set. -/
theorem gated_divisor (S : Finset B.Place) (u : Divisor B.Place) (F : Divisor B.Place → ℝ) :
    (∑ v : Divisor B.Place, if ∀ j, j ∉ S → u j = v j then F v else 0)
      = ∑ T ∈ S.powerset, F (fun j => if j ∈ S then decide (j ∈ T) else u j) := by
  have hmerge : ∀ v : Divisor B.Place, (∀ j, j ∉ S → u j = v j) →
      (fun j => if j ∈ S then decide (j ∈ S.filter (fun i => v i = true)) else u j) = v := by
    intro v hv
    funext j
    by_cases hj : j ∈ S
    · simp only [if_pos hj, Finset.mem_filter]
      cases hvj : v j
      · simp [hj, hvj]
      · simp [hj, hvj]
    · rw [if_neg hj]
      exact hv j hj
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun v => S.filter (fun j => v j = true))
    (fun T => fun j => if j ∈ S then decide (j ∈ T) else u j) ?_ ?_ ?_ ?_ ?_
  · intro v _
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro j hj
    simp [hj]
  · intro v hv
    exact hmerge v (Finset.mem_filter.mp hv).2
  · intro T hT
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    ext j
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hj, hvj⟩
      simpa [hj] using hvj
    · intro hj
      exact ⟨hTS hj, by simp [hTS hj, hj]⟩
  · intro v hv
    exact (congrArg F (hmerge v (Finset.mem_filter.mp hv).2)).symm

/-- A squarefree index vanishing on a set of places, flipped on a subset
of it, is the general index: the sum over all indices splits into the
subset of the set that the index meets there and the rest. -/
theorem split_flip (S : Finset B.Place) (F : Divisor B.Place → ℝ) :
    ∑ u : Divisor B.Place, F u
      = ∑ T ∈ S.powerset, ∑ D : Divisor B.Place,
          (if ∀ j, j ∈ S → D j = false then F (flipSet B T D) else 0) := by
  have hmerge : ∀ u : Divisor B.Place,
      flipSet B (S.filter (fun j => u j = true)) (fun j => if j ∈ S then false else u j) = u := by
    intro u
    funext j
    by_cases hj : j ∈ S
    · cases hu : u j
      · rw [flipSet_not_mem B (by simp [hj, hu])]
        simp [hj, hu]
      · rw [flipSet_mem B (by simp [hj, hu])]
        simp [hj, hu]
    · rw [flipSet_not_mem B (by simp [hj])]
      simp [hj]
  have hinner : ∀ T ∈ S.powerset, (∑ D : Divisor B.Place,
      if ∀ j, j ∈ S → D j = false then F (flipSet B T D) else 0)
      = ∑ D ∈ univ.filter (fun D : Divisor B.Place => ∀ j, j ∈ S → D j = false),
          F (flipSet B T D) := fun T _ => (Finset.sum_filter _ _).symm
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun u => (S.filter (fun j => u j = true),
      fun j => if j ∈ S then false else u j))
    (fun q => flipSet B q.1 q.2) ?_ ?_ ?_ ?_ ?_
  · intro u _
    simp only [Finset.mem_product, Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨Finset.filter_subset _ _, fun j hj => by simp [hj]⟩
  · intro q _
    exact Finset.mem_univ _
  · intro u _
    exact hmerge u
  · intro q hq
    obtain ⟨hT, hD⟩ := Finset.mem_product.mp hq
    have hTS : q.1 ⊆ S := Finset.mem_powerset.mp hT
    have hD' : ∀ j, j ∈ S → q.2 j = false := (Finset.mem_filter.mp hD).2
    refine Prod.ext_iff.mpr ⟨?_, ?_⟩
    · ext j
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hj, hv⟩
        by_cases hjT : j ∈ q.1
        · exact hjT
        · rw [flipSet_not_mem B hjT, hD' j hj] at hv
          exact absurd hv (by simp)
      · intro hj
        refine ⟨hTS hj, ?_⟩
        rw [flipSet_mem B hj, hD' j (hTS hj)]
        rfl
    · funext j
      dsimp only
      by_cases hj : j ∈ S
      · rw [if_pos hj, hD' j hj]
      · rw [if_neg hj, flipSet_not_mem B (fun hc => hj (hTS hc))]
  · intro u _
    exact (congrArg F (hmerge u)).symm

/-- The exact decomposition of the mixed coefficient at a fixed pair of
tuples: the places carrying derivatives are distributed between the two
indices, and the remaining places form a common squarefree index. -/
theorem pair_decompose (A C : B.Place → ℕ) (S : Finset B.Place)
    (hS : ∀ j, j ∉ S → A j = 0 ∧ C j = 0) (W V : Divisor B.Place → ℝ) :
    (∑ k : Divisor B.Place × Divisor B.Place,
        W k.1 * V k.2 *
          ∏ j, blockVal (coordLog B.J j.val) (B.p j) (A j) (C j) (k.1 j) (k.2 j))
      = ∑ Tu ∈ S.powerset, ∑ Tv ∈ S.powerset, ∑ D : Divisor B.Place,
          (if ∀ j, j ∈ S → D j = false then
            (∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j) (A j) (C j)
                (decide (j ∈ Tu)) (decide (j ∈ Tv))) *
              (Squarefree.weight B.p D * (W (flipSet B Tu D) * V (flipSet B Tv D)))
           else 0) := by
  classical
  rw [Fintype.sum_prod_type]
  have hterm : ∀ u v : Divisor B.Place,
      W u * V v * (∏ j, blockVal (coordLog B.J j.val) (B.p j) (A j) (C j) (u j) (v j))
        = (if ∀ j, j ∉ S → u j = v j then
            (∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j) (A j) (C j) (u j) (v j)) *
              (Squarefree.weight B.p (fun j => u j && !decide (j ∈ S)) * (W u * V v))
           else 0) := by
    intro u v
    rw [block_split B A C S u v, block_off B A C S hS u v]
    by_cases h : ∀ j, j ∉ S → u j = v j
    · rw [if_pos h, if_pos h]; ring
    · rw [if_neg h, if_neg h]; ring
  simp only [hterm]
  rw [Finset.sum_congr rfl fun u (_ : u ∈ (univ : Finset (Divisor B.Place))) =>
    gated_divisor B S u (fun v =>
      (∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j) (A j) (C j) (u j) (v j)) *
        (Squarefree.weight B.p (fun j => u j && !decide (j ∈ S)) * (W u * V v)))]
  rw [split_flip B S (fun u => ∑ Tv ∈ S.powerset,
    (∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j) (A j) (C j) (u j)
        (if j ∈ S then decide (j ∈ Tv) else u j)) *
      (Squarefree.weight B.p (fun j => u j && !decide (j ∈ S)) *
        (W u * V (fun j => if j ∈ S then decide (j ∈ Tv) else u j))))]
  refine Finset.sum_congr rfl fun Tu hTu => ?_
  have hTuS : Tu ⊆ S := Finset.mem_powerset.mp hTu
  have hpull : ∀ D : Divisor B.Place,
      (if ∀ j, j ∈ S → D j = false then
        (∑ Tv ∈ S.powerset,
          (∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j) (A j) (C j) (flipSet B Tu D j)
              (if j ∈ S then decide (j ∈ Tv) else flipSet B Tu D j)) *
            (Squarefree.weight B.p (fun j => flipSet B Tu D j && !decide (j ∈ S)) *
              (W (flipSet B Tu D) *
                V (fun j => if j ∈ S then decide (j ∈ Tv) else flipSet B Tu D j))))
       else 0)
      = ∑ Tv ∈ S.powerset,
          (if ∀ j, j ∈ S → D j = false then
            (∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j) (A j) (C j)
                (decide (j ∈ Tu)) (decide (j ∈ Tv))) *
              (Squarefree.weight B.p D * (W (flipSet B Tu D) * V (flipSet B Tv D)))
           else 0) := by
    intro D
    by_cases hD : ∀ j, j ∈ S → D j = false
    · rw [if_pos hD]
      refine Finset.sum_congr rfl fun Tv hTv => ?_
      have hTvS : Tv ⊆ S := Finset.mem_powerset.mp hTv
      have hu : ∀ j ∈ S, flipSet B Tu D j = decide (j ∈ Tu) := by
        intro j hj
        by_cases hjT : j ∈ Tu
        · rw [flipSet_mem B hjT, hD j hj]
          simp [hjT]
        · rw [flipSet_not_mem B hjT, hD j hj]
          simp [hjT]
      have hv : (fun j => if j ∈ S then decide (j ∈ Tv) else flipSet B Tu D j)
          = flipSet B Tv D := by
        funext j
        by_cases hj : j ∈ S
        · rw [if_pos hj]
          by_cases hjT : j ∈ Tv
          · rw [flipSet_mem B hjT, hD j hj]
            simp [hjT]
          · rw [flipSet_not_mem B hjT, hD j hj]
            simp [hjT]
        · rw [if_neg hj, flipSet_not_mem B (fun hc => hj (hTuS hc)),
            flipSet_not_mem B (fun hc => hj (hTvS hc))]
      have hw : (fun j => flipSet B Tu D j && !decide (j ∈ S)) = D := by
        funext j
        by_cases hj : j ∈ S
        · simp only [hj, decide_true, Bool.not_true, Bool.and_false]
          exact (hD j hj).symm
        · simp only [hj, decide_false, Bool.not_false, Bool.and_true]
          exact flipSet_not_mem B (fun hc => hj (hTuS hc)) D
      rw [if_pos hD, hv, hw]
      refine congrArg (fun z => z * _) (prod_congr rfl fun j hj => ?_)
      rw [hu j hj]
      congr 1
      rw [if_pos hj]
    · rw [if_neg hD, Finset.sum_congr rfl fun Tv _ => if_neg hD, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun D (_ : D ∈ (univ : Finset (Divisor B.Place))) => hpull D,
    Finset.sum_comm]

/-- The cutoff is an indicator. -/
theorem cut_idem (D : Divisor B.Place) :
    Squarefree.cut B.p B.X D * Squarefree.cut B.p B.X D = Squarefree.cut B.p B.X D := by
  unfold Squarefree.cut
  by_cases h : index B.p D ≤ B.X
  · simp [h]
  · simp [h]

/-- The two profiles at a common index with two sets of primes inserted:
both cutoff discrepancies are removed exactly, and what remains is the
common cutoff with the two tests at their own shifts. -/
theorem pair_profiles (I : Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a) {g f : ℝ → ℝ}
    (hg : Rank.Test a g) (hf : Rank.Test a f) {S Tu Tv : Finset (boxAt I P a).Place}
    (hTu : Tu ⊆ S) (hTv : Tv ⊆ S)
    {D : Divisor (boxAt I P a).Place} (hD : ∀ j ∈ S, D j = false) :
    profileOf (boxAt I P a) (extension a g) (flipSet (boxAt I P a) Tu D) *
        profileOf (boxAt I P a) (extension a f) (flipSet (boxAt I P a) Tv D)
      = Squarefree.cut (boxAt I P a).p (boxAt I P a).X D *
        (g ((∑ j ∈ Tu, coordLog I j.val) + log (index (boxAt I P a).p D) / T I) *
          f ((∑ j ∈ Tv, coordLog I j.val) + log (index (boxAt I P a).p D) / T I)) := by
  have hDu : ∀ j ∈ Tu, D j = false := fun j hj => hD j (hTu hj)
  have hDv : ∀ j ∈ Tv, D j = false := fun j hj => hD j (hTv hj)
  have hcu := cut_flipSet_profile (boxAt I P a) hg (log_boxAt I P a) (boxX_pos I P a) Tu hDu
  have hcv := cut_flipSet_profile (boxAt I P a) hf (log_boxAt I P a) (boxX_pos I P a) Tv hDv
  rw [boxAt_J] at hcu hcv
  rw [profile_flipSet I P ha g Tu hDu, profile_flipSet I P ha f Tv hDv, hcu, hcv]
  linear_combination (g ((∑ j ∈ Tu, coordLog I j.val) + log (index (boxAt I P a).p D) / T I) *
    f ((∑ j ∈ Tv, coordLog I j.val) + log (index (boxAt I P a).p D) / T I)) *
      cut_idem (boxAt I P a) D

/-- The correction from the common indices that already meet the set of
places carrying derivatives, in the two-sided setting. -/
def corrPairSet (g f : ℝ → ℝ) (u v : ℝ) (S : Finset B.Place) : ℝ :=
  ∑ c : Divisor B.Place, if ∀ j ∈ S, c j = false then 0 else
    Squarefree.weight B.p c * Squarefree.cut B.p B.X c / (B.c * T B.J) *
      (g (u + log (index B.p c) / T B.J) * f (v + log (index B.p c) / T B.J))

/-- The normalized two-sided inner sum is the common evaluation of the
product of the two shifted tests, minus the correction. -/
theorem inner_div_pair (g f : ℝ → ℝ) (u v : ℝ) (S : Finset B.Place) :
    (∑ c : Divisor B.Place, if ∀ j ∈ S, c j = false then
        Squarefree.weight B.p c *
          (Squarefree.cut B.p B.X c * (g (u + log (index B.p c) / T B.J) *
            f (v + log (index B.p c) / T B.J)))
      else 0) / (B.c * T B.J)
      = (commonAtoms B).eval (fun x => g (u + x) * f (v + x)) - corrPairSet B g f u v S := by
  rw [Finset.sum_div, commonAtoms_eval, corrPairSet, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  by_cases hc : ∀ j ∈ S, c j = false
  · rw [if_pos hc, if_pos hc, sub_zero]
    show _ = Squarefree.weight B.p c * Squarefree.cut B.p B.X c / (B.c * T B.J) * _
    ring
  · rw [if_neg hc, if_neg hc, zero_div]
    show 0 = Squarefree.weight B.p c * Squarefree.cut B.p B.X c / (B.c * T B.J) * _ - _
    ring

/-- The places that either tuple touches. -/
def jointSupport {M N : ℕ} (c : Fin M → B.Place) (e : Fin N → B.Place) : Finset B.Place :=
  support B c ∪ support B e

theorem not_mem_jointSupport {M N : ℕ} (c : Fin M → B.Place) (e : Fin N → B.Place)
    {j : B.Place} (hj : j ∉ jointSupport B c e) : multi c j = 0 ∧ multi e j = 0 := by
  rw [jointSupport, Finset.mem_union] at hj
  push_neg at hj
  constructor
  · have := hj.1
    rw [mem_support] at this
    simpa [mult_eq_multi] using this
  · have := hj.2
    rw [mem_support] at this
    simpa [mult_eq_multi] using this

set_option maxHeartbeats 1600000 in
/-- The exact expansion of the mixed Taylor coefficient of (21.5): the
places carrying derivatives are split between the two indices, the rest
form a common squarefree index, and what is left of the index sum is the
common evaluation of the two shifted tests, minus the correction from the
indices that already meet those places. -/
theorem mixed_exact (I : Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a) {g f : ℝ → ℝ}
    (hg : Rank.Test a g) (hf : Rank.Test a f) (M N : ℕ) :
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
    · rw [if_pos hD, if_pos hD, pair_profiles I P ha hg hf hTuS hTvS hD]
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

/-- The two-sided correction is bounded by the mass of the indices that
meet the set of places carrying derivatives, exactly as at one index. -/
theorem corr_pair_le {g f : ℝ → ℝ} {G F : ℝ} (hG0 : 0 ≤ G) (hF0 : 0 ≤ F)
    (hG : ∀ x, 0 ≤ x → |g x| ≤ G) (hF : ∀ x, 0 ≤ x → |f x| ≤ F)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (S : Finset B.Place) :
    |corrPairSet B g f u v S| ≤ (G * F) * (∑ j ∈ S, 1/(B.p j - 1)) * totalMass B := by
  have hBc : (0:ℝ) ≤ B.c * T B.J := Bc_nonneg B
  have hinv : (0:ℝ) ≤ (B.c * T B.J)⁻¹ := inv_nonneg.mpr hBc
  have hgate : ∀ c : Divisor B.Place,
      (if ∀ j ∈ S, c j = false then (0:ℝ) else
        Squarefree.weight B.p c * Squarefree.cut B.p B.X c)
      = (if ∀ j ∈ S, ¬ c j then (0:ℝ) else
        Squarefree.weight B.p c * Squarefree.cut B.p B.X c) := by
    intro c
    refine if_congr ?_ rfl rfl
    constructor
    · intro h j hj
      simp [h j hj]
    · intro h j hj
      simpa using h j hj
  have key : |corrPairSet B g f u v S| ≤ (G * F) * ((∑ c : Divisor B.Place,
      if ∀ j ∈ S, c j = false then 0 else
        Squarefree.weight B.p c * Squarefree.cut B.p B.X c) * (B.c * T B.J)⁻¹) := by
    rw [corrPairSet, Finset.sum_mul, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
    by_cases hc : ∀ j ∈ S, c j = false
    · rw [if_pos hc, if_pos hc]
      simp
    · rw [if_neg hc, if_neg hc, abs_mul,
        abs_of_nonneg (div_nonneg (mul_nonneg (weight_nonneg B c) (cut_nonneg B c)) hBc),
        div_eq_mul_inv, mul_comm (G * F)]
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (mul_nonneg (weight_nonneg B c) (cut_nonneg B c)) hinv)
      rw [abs_mul]
      exact mul_le_mul (hG _ (by linarith [log_index_nonneg B c]))
        (hF _ (by linarith [log_index_nonneg B c])) (abs_nonneg _) hG0
  refine key.trans ?_
  have hmass : (∑ c : Divisor B.Place,
      if ∀ j ∈ S, c j = false then (0:ℝ) else
        Squarefree.weight B.p c * Squarefree.cut B.p B.X c)
      ≤ (∑ j ∈ S, 1/(B.p j - 1)) *
        ∑ c : Divisor B.Place, Squarefree.weight B.p c * Squarefree.cut B.p B.X c :=
    le_trans (le_of_eq (Finset.sum_congr rfl fun c _ => hgate c)) (mass_meets_set B S)
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hmass hinv) (mul_nonneg hG0 hF0)) (le_of_eq ?_)
  rw [totalMass_inv]
  ring

/-- A place whose derivatives come from one side only, carried by one of
the two indices: the main configuration, with a single `1/(p-1)`.  The
value does not depend on which index carries the place, because the
mixed kernel `2 - b - d` is a sum. -/
theorem blockVal_pure (l p : ℝ) {A C : ℕ} (h : ¬(A = 0 ∧ C = 0)) (hAC : A = 0 ∨ C = 0)
    {u v : Bool} (huv : (u != v) = true) :
    blockVal l p A C u v = -((-l)^(A+C)/(p-1)) := by
  cases u with
  | false =>
      cases v with
      | false => simp at huv
      | true => exact blockVal_right_pure l p h hAC
  | true =>
      cases v with
      | false => exact blockVal_left_pure l p h hAC
      | true => simp at huv

/-- A place hit by both tuples contributes nothing unless both indices
are split there. -/
theorem blockVal_cross (l p : ℝ) {A C : ℕ} (hA : A ≠ 0) (hC : C ≠ 0) {u v : Bool}
    (huv : (u && v) = false) : blockVal l p A C u v = 0 := by
  cases u with
  | false =>
      cases v with
      | false => exact blockVal_none l p (fun hc => hA hc.1)
      | true => exact blockVal_right_mixed l p hA hC
  | true =>
      cases v with
      | false => exact blockVal_left_mixed l p hA hC
      | true => simp at huv

/-- A place where both indices are split carries two inverse factors. -/
theorem blockVal_tt_bound (l : ℝ) {p : ℝ} (hp : 1 < p) {A C : ℕ} (h : ¬(A = 0 ∧ C = 0)) :
    |blockVal l p A C true true| ≤ ((2*|l|)^(A+C) + 3*|l|^(A+C))/(p-1)^2 := by
  have hp1 : (0:ℝ) < p - 1 := by linarith
  have hsq : (0:ℝ) < (p-1)^2 := by positivity
  have habs : ∀ n : ℕ, |(-l)^n| = |l|^n := by
    intro n
    rw [abs_pow, abs_neg]
  have e1 : ∀ n : ℕ, |(-(2*l))^n| = (2*|l|)^n := by
    intro n
    rw [abs_pow, abs_neg, abs_mul]
    norm_num
  have e2 : ∀ n : ℕ, |3*(-l)^n| = 3*|l|^n := by
    intro n
    rw [abs_mul, habs]
    norm_num
  by_cases hA : A = 0
  · subst hA
    by_cases hC : C = 0
    · exact absurd ⟨rfl, hC⟩ h
    · rw [blockVal_both_right l p hC, abs_div, abs_of_pos hsq, zero_add]
      refine div_le_div_of_nonneg_right ?_ hsq.le
      calc |(-(2*l))^C - 3*(-l)^C| ≤ |(-(2*l))^C| + |3*(-l)^C| := abs_sub _ _
        _ = (2*|l|)^C + 3*|l|^C := by rw [e1 C, e2 C]
  · by_cases hC : C = 0
    · subst hC
      rw [blockVal_both_left l p hA, abs_div, abs_of_pos hsq, add_zero]
      refine div_le_div_of_nonneg_right ?_ hsq.le
      calc |(-(2*l))^A - 3*(-l)^A| ≤ |(-(2*l))^A| + |3*(-l)^A| := abs_sub _ _
        _ = (2*|l|)^A + 3*|l|^A := by rw [e1 A, e2 A]
    · rw [blockVal_both_mixed l p hA hC, abs_div, abs_of_pos hsq]
      refine div_le_div_of_nonneg_right ?_ hsq.le
      rw [habs]
      have h1 : |l|^(A+C) ≤ (2*|l|)^(A+C) :=
        pow_le_pow_left₀ (abs_nonneg l) (by linarith [abs_nonneg l]) _
      have h2 : (0:ℝ) ≤ 3*|l|^(A+C) := by positivity
      linarith

/-- One uniform bound for every configuration at a place carrying a
derivative: a single inverse factor, since `1/(p-1) <= 1`. -/
theorem blockVal_bound {l p : ℝ} (hl : 0 ≤ l) (hp : 2 ≤ p) {A C : ℕ}
    (h : ¬(A = 0 ∧ C = 0)) (u v : Bool) :
    |blockVal l p A C u v| ≤ ((2*l)^(A+C) + 3*l^(A+C))/(p-1) := by
  have hp1 : (1:ℝ) ≤ p - 1 := by linarith
  have hp0 : (0:ℝ) < p - 1 := by linarith
  have hX : (0:ℝ) ≤ (2*l)^(A+C) + 3*l^(A+C) := by positivity
  have hRnn : (0:ℝ) ≤ ((2*l)^(A+C) + 3*l^(A+C))/(p-1) := div_nonneg hX hp0.le
  have hpure : l^(A+C)/(p-1) ≤ ((2*l)^(A+C) + 3*l^(A+C))/(p-1) := by
    refine div_le_div_of_nonneg_right ?_ hp0.le
    have h1 : l^(A+C) ≤ (2*l)^(A+C) := pow_le_pow_left₀ hl (by linarith) _
    have h2 : (0:ℝ) ≤ 3*l^(A+C) := by positivity
    linarith
  have habs : |(-l)^(A+C)| = l^(A+C) := by
    rw [abs_pow, abs_neg, abs_of_nonneg hl]
  cases u with
  | false =>
      cases v with
      | false =>
          rw [blockVal_none l p h, abs_zero]
          exact hRnn
      | true =>
          by_cases hA : A = 0
          · rw [blockVal_right_pure l p h (Or.inl hA), abs_neg, abs_div,
              abs_of_pos hp0, habs]
            exact hpure
          · by_cases hC : C = 0
            · rw [blockVal_right_pure l p h (Or.inr hC), abs_neg, abs_div,
                abs_of_pos hp0, habs]
              exact hpure
            · rw [blockVal_right_mixed l p hA hC, abs_zero]
              exact hRnn
  | true =>
      cases v with
      | false =>
          by_cases hA : A = 0
          · rw [blockVal_left_pure l p h (Or.inl hA), abs_neg, abs_div,
              abs_of_pos hp0, habs]
            exact hpure
          · by_cases hC : C = 0
            · rw [blockVal_left_pure l p h (Or.inr hC), abs_neg, abs_div,
                abs_of_pos hp0, habs]
              exact hpure
            · rw [blockVal_left_mixed l p hA hC, abs_zero]
              exact hRnn
      | true =>
          refine (blockVal_tt_bound l (by linarith : (1:ℝ) < p) h).trans ?_
          rw [abs_of_nonneg hl]
          rw [div_le_div_iff₀ (by positivity) hp0]
          exact mul_le_mul_of_nonneg_left (by nlinarith : p - 1 ≤ (p-1)^2) hX

/-- The same bound over the whole joint support. -/
theorem block_prod_bound (A C : B.Place → ℕ) (S : Finset B.Place)
    (hS : ∀ j ∈ S, ¬(A j = 0 ∧ C j = 0)) (u v : Divisor B.Place) :
    |∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j) (A j) (C j) (u j) (v j)|
      ≤ ∏ j ∈ S, ((2*coordLog B.J j.val)^(A j + C j) +
          3*coordLog B.J j.val^(A j + C j))/(B.p j - 1) := by
  rw [Finset.abs_prod]
  refine Finset.prod_le_prod (fun j _ => abs_nonneg _) fun j hj => ?_
  exact blockVal_bound (coordLog_place_nonneg B j) (place_two B j) (hS j hj) (u j) (v j)

/-- A pair of index sets that leaves a place of the joint support
untouched contributes nothing. -/
theorem block_prod_gate (A C : B.Place → ℕ) (S : Finset B.Place)
    (hS : ∀ j ∈ S, ¬(A j = 0 ∧ C j = 0)) (Tu Tv : Finset B.Place)
    (h : ¬ (S ⊆ Tu ∪ Tv)) :
    (∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j) (A j) (C j)
        (decide (j ∈ Tu)) (decide (j ∈ Tv))) = 0 := by
  refine block_gate B A C S hS (fun j => decide (j ∈ Tu)) (fun j => decide (j ∈ Tv)) ?_
  intro hall
  refine h fun j hj => ?_
  rcases hall j hj with hu | hv
  · exact Finset.mem_union_left _ (by simpa using hu)
  · exact Finset.mem_union_right _ (by simpa using hv)

/-- A place where both indices are split costs one further `1/(p-1)`:
this is what sends the overlapping configurations to zero. -/
theorem block_prod_overlap (A C : B.Place → ℕ) (S : Finset B.Place)
    (hS : ∀ j ∈ S, ¬(A j = 0 ∧ C j = 0)) (Tu Tv : Finset B.Place)
    {j₀ : B.Place} (hj₀ : j₀ ∈ S) (hu : j₀ ∈ Tu) (hv : j₀ ∈ Tv) :
    |∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j) (A j) (C j)
        (decide (j ∈ Tu)) (decide (j ∈ Tv))|
      ≤ (∏ j ∈ S, ((2*coordLog B.J j.val)^(A j + C j) +
          3*coordLog B.J j.val^(A j + C j))/(B.p j - 1)) * (1/(B.p j₀ - 1)) := by
  have hp2 := place_two B j₀
  have hp0 : (0:ℝ) < B.p j₀ - 1 := by linarith
  have hl0 := coordLog_place_nonneg B j₀
  have hX0 : (0:ℝ) ≤ (2*coordLog B.J j₀.val)^(A j₀ + C j₀) +
      3*coordLog B.J j₀.val^(A j₀ + C j₀) := by positivity
  have hone := Finset.mul_prod_erase S (fun j =>
    blockVal (coordLog B.J j.val) (B.p j) (A j) (C j)
      (decide (j ∈ Tu)) (decide (j ∈ Tv))) hj₀
  have htwo := Finset.mul_prod_erase S (fun j =>
    ((2*coordLog B.J j.val)^(A j + C j) +
      3*coordLog B.J j.val^(A j + C j))/(B.p j - 1)) hj₀
  have h1 : |blockVal (coordLog B.J j₀.val) (B.p j₀) (A j₀) (C j₀)
      (decide (j₀ ∈ Tu)) (decide (j₀ ∈ Tv))|
      ≤ ((2*coordLog B.J j₀.val)^(A j₀ + C j₀) +
          3*coordLog B.J j₀.val^(A j₀ + C j₀))/(B.p j₀ - 1)^2 := by
    rw [decide_eq_true hu, decide_eq_true hv]
    have := blockVal_tt_bound (coordLog B.J j₀.val) (by linarith : (1:ℝ) < B.p j₀)
      (hS j₀ hj₀)
    rwa [abs_of_nonneg hl0] at this
  have h2 : |∏ j ∈ S.erase j₀, blockVal (coordLog B.J j.val) (B.p j) (A j) (C j)
      (decide (j ∈ Tu)) (decide (j ∈ Tv))|
      ≤ ∏ j ∈ S.erase j₀, ((2*coordLog B.J j.val)^(A j + C j) +
          3*coordLog B.J j.val^(A j + C j))/(B.p j - 1) :=
    block_prod_bound B A C (S.erase j₀)
      (fun j hj => hS j (Finset.mem_of_mem_erase hj)) _ _
  have hprodnn : (0:ℝ) ≤ ∏ j ∈ S.erase j₀, ((2*coordLog B.J j.val)^(A j + C j) +
      3*coordLog B.J j.val^(A j + C j))/(B.p j - 1) := by
    refine Finset.prod_nonneg fun j _ => ?_
    have hpj := place_two B j
    have hlj := coordLog_place_nonneg B j
    have : (0:ℝ) < B.p j - 1 := by linarith
    positivity
  rw [← hone, ← htwo, abs_mul]
  calc |blockVal (coordLog B.J j₀.val) (B.p j₀) (A j₀) (C j₀)
          (decide (j₀ ∈ Tu)) (decide (j₀ ∈ Tv))| *
        |∏ j ∈ S.erase j₀, blockVal (coordLog B.J j.val) (B.p j) (A j) (C j)
          (decide (j ∈ Tu)) (decide (j ∈ Tv))|
      ≤ (((2*coordLog B.J j₀.val)^(A j₀ + C j₀) +
            3*coordLog B.J j₀.val^(A j₀ + C j₀))/(B.p j₀ - 1)^2) *
          ∏ j ∈ S.erase j₀, ((2*coordLog B.J j.val)^(A j + C j) +
            3*coordLog B.J j.val^(A j + C j))/(B.p j - 1) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = (((2*coordLog B.J j₀.val)^(A j₀ + C j₀) +
            3*coordLog B.J j₀.val^(A j₀ + C j₀))/(B.p j₀ - 1) *
          ∏ j ∈ S.erase j₀, ((2*coordLog B.J j.val)^(A j + C j) +
            3*coordLog B.J j.val^(A j + C j))/(B.p j - 1)) * (1/(B.p j₀ - 1)) := by
        field_simp
        ring

/-- A place hit by both tuples and split in only one index contributes
nothing. -/
theorem block_prod_cross (A C : B.Place → ℕ) (S : Finset B.Place) (Tu Tv : Finset B.Place)
    {j₀ : B.Place} (hj₀ : j₀ ∈ S) (hA : A j₀ ≠ 0) (hC : C j₀ ≠ 0)
    (h : ¬(j₀ ∈ Tu ∧ j₀ ∈ Tv)) :
    (∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j) (A j) (C j)
        (decide (j ∈ Tu)) (decide (j ∈ Tv))) = 0 := by
  refine Finset.prod_eq_zero hj₀ (blockVal_cross _ _ hA hC ?_)
  by_cases hu : j₀ ∈ Tu
  · have hv : j₀ ∉ Tv := fun hc => h ⟨hu, hc⟩
    simp [hu, hv]
  · simp [hu]

/-- The main configuration: every place of the joint support is hit by
one tuple only and carried by exactly one index.  There the block is the
pure value at every place. -/
theorem block_prod_main (A C : B.Place → ℕ) (S : Finset B.Place)
    (hS : ∀ j ∈ S, ¬(A j = 0 ∧ C j = 0)) (Tu Tv : Finset B.Place)
    (hcover : S ⊆ Tu ∪ Tv) (hdisj : ∀ j ∈ S, ¬(j ∈ Tu ∧ j ∈ Tv))
    (hpure : ∀ j ∈ S, A j = 0 ∨ C j = 0) :
    (∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j) (A j) (C j)
        (decide (j ∈ Tu)) (decide (j ∈ Tv)))
      = ∏ j ∈ S, -((-coordLog B.J j.val)^(A j + C j)/(B.p j - 1)) := by
  refine Finset.prod_congr rfl fun j hj => ?_
  refine blockVal_pure _ _ (hS j hj) (hpure j hj) ?_
  rcases Finset.mem_union.mp (hcover hj) with h | h
  · have hv : j ∉ Tv := fun hc => hdisj j hj ⟨h, hc⟩
    simp [h, hv]
  · have hu : j ∉ Tu := fun hc => hdisj j hj ⟨hc, h⟩
    simp [h, hu]

/-- The sum over the two index sets splits into the main configuration
and the overlapping one: the pairs that leave a place of the joint
support untouched contribute nothing. -/
theorem pair_inner_split (A C : B.Place → ℕ) (S : Finset B.Place)
    (hS : ∀ j ∈ S, ¬(A j = 0 ∧ C j = 0)) (F : Finset B.Place → Finset B.Place → ℝ) :
    (∑ Tu ∈ S.powerset, ∑ Tv ∈ S.powerset,
        (∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j) (A j) (C j)
            (decide (j ∈ Tu)) (decide (j ∈ Tv))) * F Tu Tv)
      = (∑ q ∈ (S.powerset ×ˢ S.powerset).filter
            (fun q => ¬ (∃ j ∈ S, j ∈ q.1 ∧ j ∈ q.2) ∧ S ⊆ q.1 ∪ q.2),
          (∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j) (A j) (C j)
              (decide (j ∈ q.1)) (decide (j ∈ q.2))) * F q.1 q.2)
        + ∑ q ∈ (S.powerset ×ˢ S.powerset).filter (fun q => ∃ j ∈ S, j ∈ q.1 ∧ j ∈ q.2),
            (∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j) (A j) (C j)
                (decide (j ∈ q.1)) (decide (j ∈ q.2))) * F q.1 q.2 := by
  classical
  set G : Finset B.Place × Finset B.Place → ℝ := fun q =>
    (∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j) (A j) (C j)
        (decide (j ∈ q.1)) (decide (j ∈ q.2))) * F q.1 q.2 with hG
  set P := S.powerset ×ˢ S.powerset with hP
  have hsum : (∑ Tu ∈ S.powerset, ∑ Tv ∈ S.powerset,
      (∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j) (A j) (C j)
          (decide (j ∈ Tu)) (decide (j ∈ Tv))) * F Tu Tv) = ∑ q ∈ P, G q :=
    (Finset.sum_product' S.powerset S.powerset (fun Tu Tv =>
      (∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j) (A j) (C j)
          (decide (j ∈ Tu)) (decide (j ∈ Tv))) * F Tu Tv)).symm
  have split1 := Finset.sum_filter_add_sum_filter_not P
    (fun q => ∃ j ∈ S, j ∈ q.1 ∧ j ∈ q.2) G
  have split2 := Finset.sum_filter_add_sum_filter_not
    (P.filter (fun q => ¬ (∃ j ∈ S, j ∈ q.1 ∧ j ∈ q.2)))
    (fun q => S ⊆ q.1 ∪ q.2) G
  have hzero : (∑ q ∈ (P.filter (fun q => ¬ (∃ j ∈ S, j ∈ q.1 ∧ j ∈ q.2))).filter
      (fun q => ¬ (S ⊆ q.1 ∪ q.2)), G q) = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq2 := (Finset.mem_filter.mp hq).2
    rw [hG]
    simp only
    rw [block_prod_gate B A C S hS q.1 q.2 hq2, zero_mul]
  have hmerge : (P.filter (fun q => ¬ (∃ j ∈ S, j ∈ q.1 ∧ j ∈ q.2))).filter
      (fun q => S ⊆ q.1 ∪ q.2)
      = P.filter (fun q => ¬ (∃ j ∈ S, j ∈ q.1 ∧ j ∈ q.2) ∧ S ⊆ q.1 ∪ q.2) := by
    rw [Finset.filter_filter]
  rw [hmerge, hzero, add_zero] at split2
  rw [hsum, ← split1, ← split2]
  ring

/-- In the main configuration a place hit by both tuples kills the term,
so only pairs of tuples with disjoint supports contribute. -/
theorem pair_main_cross_zero (A C : B.Place → ℕ) (S : Finset B.Place)
    (hcross : ¬ ∀ j ∈ S, A j = 0 ∨ C j = 0) (F : Finset B.Place → Finset B.Place → ℝ) :
    (∑ q ∈ (S.powerset ×ˢ S.powerset).filter
        (fun q => ¬ (∃ j ∈ S, j ∈ q.1 ∧ j ∈ q.2) ∧ S ⊆ q.1 ∪ q.2),
      (∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j) (A j) (C j)
          (decide (j ∈ q.1)) (decide (j ∈ q.2))) * F q.1 q.2) = 0 := by
  classical
  push_neg at hcross
  obtain ⟨j₀, hj₀, hA, hC⟩ := hcross
  refine Finset.sum_eq_zero fun q hq => ?_
  have hno := (Finset.mem_filter.mp hq).2.1
  have hq12 : ¬(j₀ ∈ q.1 ∧ j₀ ∈ q.2) := fun hc => hno ⟨j₀, hj₀, hc.1, hc.2⟩
  rw [block_prod_cross B A C S q.1 q.2 hj₀ hA hC hq12, zero_mul]

/-- In the main configuration, with the supports disjoint, the block
product is the pure product and comes out of the sum. -/
theorem pair_main_value (A C : B.Place → ℕ) (S : Finset B.Place)
    (hS : ∀ j ∈ S, ¬(A j = 0 ∧ C j = 0)) (hpure : ∀ j ∈ S, A j = 0 ∨ C j = 0)
    (F : Finset B.Place → Finset B.Place → ℝ) :
    (∑ q ∈ (S.powerset ×ˢ S.powerset).filter
        (fun q => ¬ (∃ j ∈ S, j ∈ q.1 ∧ j ∈ q.2) ∧ S ⊆ q.1 ∪ q.2),
      (∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j) (A j) (C j)
          (decide (j ∈ q.1)) (decide (j ∈ q.2))) * F q.1 q.2)
      = (∏ j ∈ S, -((-coordLog B.J j.val)^(A j + C j)/(B.p j - 1))) *
        ∑ q ∈ (S.powerset ×ˢ S.powerset).filter
          (fun q => ¬ (∃ j ∈ S, j ∈ q.1 ∧ j ∈ q.2) ∧ S ⊆ q.1 ∪ q.2), F q.1 q.2 := by
  classical
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨hno, hcov⟩ := (Finset.mem_filter.mp hq).2
  have hdisj : ∀ j ∈ S, ¬(j ∈ q.1 ∧ j ∈ q.2) := fun j hj hc => hno ⟨j, hj, hc.1, hc.2⟩
  rw [block_prod_main B A C S hS q.1 q.2 hcov hdisj hpure]

/-- The main configurations are the ways of splitting the joint support
between the two indices. -/
theorem main_pairs_reindex (S : Finset B.Place) (F : Finset B.Place → Finset B.Place → ℝ) :
    (∑ q ∈ (S.powerset ×ˢ S.powerset).filter
        (fun q => ¬ (∃ j ∈ S, j ∈ q.1 ∧ j ∈ q.2) ∧ S ⊆ q.1 ∪ q.2), F q.1 q.2)
      = ∑ T ∈ S.powerset, F T (S \ T) := by
  classical
  have hkey : ∀ q ∈ (S.powerset ×ˢ S.powerset).filter
      (fun q => ¬ (∃ j ∈ S, j ∈ q.1 ∧ j ∈ q.2) ∧ S ⊆ q.1 ∪ q.2), q.2 = S \ q.1 := by
    intro q hq
    obtain ⟨hmem, hno, hcov⟩ := Finset.mem_filter.mp hq
    have h2 : q.2 ⊆ S := Finset.mem_powerset.mp (Finset.mem_product.mp hmem).2
    ext j
    constructor
    · intro hj
      exact Finset.mem_sdiff.mpr ⟨h2 hj, fun hc => hno ⟨j, h2 hj, hc, hj⟩⟩
    · intro hj
      obtain ⟨hjS, hj1⟩ := Finset.mem_sdiff.mp hj
      rcases Finset.mem_union.mp (hcov hjS) with h | h
      · exact absurd h hj1
      · exact h
  refine Finset.sum_nbij' (fun q => q.1) (fun T => (T, S \ T)) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
  · intro T hT
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hT, ?_⟩, ?_, ?_⟩
    · exact Finset.mem_powerset.mpr (Finset.sdiff_subset)
    · rintro ⟨j, _, hj1, hj2⟩
      exact (Finset.mem_sdiff.mp hj2).2 hj1
    · intro j hj
      by_cases hjT : j ∈ T
      · exact Finset.mem_union_left _ hjT
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj, hjT⟩)
  · intro q hq
    exact Prod.ext_iff.mpr ⟨rfl, (hkey q hq).symm⟩
  · intro T _
    rfl
  · intro q hq
    rw [hkey q hq]

/-- The pure product in the form the grouping needs: a sign, the inverse
factors of the places, and the powers of their logarithms. -/
theorem pure_prod_sign (n : B.Place → ℕ) (S : Finset B.Place) :
    (∏ j ∈ S, -((-coordLog B.J j.val)^(n j)/(B.p j - 1)))
      = (-1:ℝ)^((∑ j ∈ S, n j) + S.card) *
        ((∏ j ∈ S, 1/(B.p j - 1)) * ∏ j ∈ S, coordLog B.J j.val^(n j)) := by
  have hfac : ∀ j : B.Place, -((-coordLog B.J j.val)^(n j)/(B.p j - 1))
      = (-1:ℝ)^(n j + 1) * (coordLog B.J j.val^(n j) * (1/(B.p j - 1))) := by
    intro j
    rw [neg_pow, pow_succ]
    ring
  have hcard : (∑ j ∈ S, (n j + 1)) = (∑ j ∈ S, n j) + S.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  simp only [hfac]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_mul_distrib, hcard]
  ring

/-- In the main configuration the two tuples have disjoint supports. -/
theorem supports_disjoint {M N : ℕ} (c : Fin M → B.Place) (e : Fin N → B.Place)
    (hpure : ∀ j ∈ jointSupport B c e, multi c j = 0 ∨ multi e j = 0) :
    Disjoint (support B c) (support B e) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  have h1 : multi c j ≠ 0 := by
    have := (mem_support B c j).mp hj1
    rwa [mult_eq_multi] at this
  have h2 : multi e j ≠ 0 := by
    have := (mem_support B e j).mp hj2
    rwa [mult_eq_multi] at this
  rcases hpure j (Finset.mem_union_left _ hj1) with h | h
  · exact h1 h
  · exact h2 h

/-- With disjoint supports the pure product factors over the two tuples,
each place carrying the multiplicity of the tuple that touches it. -/
theorem pure_prod_split {M N : ℕ} (c : Fin M → B.Place) (e : Fin N → B.Place)
    (hpure : ∀ j ∈ jointSupport B c e, multi c j = 0 ∨ multi e j = 0) :
    (∏ j ∈ jointSupport B c e,
        -((-coordLog B.J j.val)^(multi c j + multi e j)/(B.p j - 1)))
      = (∏ j ∈ support B c, -((-coordLog B.J j.val)^(multi c j)/(B.p j - 1))) *
        ∏ j ∈ support B e, -((-coordLog B.J j.val)^(multi e j)/(B.p j - 1)) := by
  rw [jointSupport, Finset.prod_union (supports_disjoint B c e hpure)]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j hj => ?_)
    (Finset.prod_congr rfl fun j hj => ?_)
  · have h2 : multi e j = 0 := by
      by_contra hc
      exact (mem_support B c j).mp hj (by
        rw [mult_eq_multi]
        rcases hpure j (Finset.mem_union_left _ hj) with h | h
        · exact h
        · exact absurd h hc)
    rw [h2, add_zero]
  · have h1 : multi c j = 0 := by
      by_contra hc
      rcases hpure j (Finset.mem_union_right _ hj) with h | h
      · exact hc h
      · exact absurd h (by
          have := (mem_support B e j).mp hj
          rwa [mult_eq_multi] at this)
    rw [h1, zero_add]

/-- Splitting the joint support between the two indices, when the two
tuples have disjoint supports, is splitting each support separately. -/
theorem split_subsets_disjoint (S₁ S₂ : Finset B.Place) (hd : Disjoint S₁ S₂)
    (F : Finset B.Place → ℝ) :
    (∑ T ∈ (S₁ ∪ S₂).powerset, F T)
      = ∑ T₁ ∈ S₁.powerset, ∑ T₂ ∈ S₂.powerset, F (T₁ ∪ T₂) := by
  classical
  rw [← Finset.sum_product' S₁.powerset S₂.powerset (fun T₁ T₂ => F (T₁ ∪ T₂))]
  refine Finset.sum_nbij' (fun T => (T ∩ S₁, T ∩ S₂)) (fun q => q.1 ∪ q.2) ?_ ?_ ?_ ?_ ?_
  · intro T _
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq
    refine Finset.mem_powerset.mpr (Finset.union_subset ?_ ?_)
    · exact (Finset.mem_powerset.mp h1).trans Finset.subset_union_left
    · exact (Finset.mem_powerset.mp h2).trans Finset.subset_union_right
  · intro T hT
    have hTS : T ⊆ S₁ ∪ S₂ := Finset.mem_powerset.mp hT
    dsimp only
    ext j
    constructor
    · intro hj
      rcases Finset.mem_union.mp hj with h | h
      · exact (Finset.mem_inter.mp h).1
      · exact (Finset.mem_inter.mp h).1
    · intro hj
      rcases Finset.mem_union.mp (hTS hj) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hj, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hj, h⟩)
  · intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq
    have hq1 : q.1 ⊆ S₁ := Finset.mem_powerset.mp h1
    have hq2 : q.2 ⊆ S₂ := Finset.mem_powerset.mp h2
    dsimp only
    refine Prod.ext_iff.mpr ⟨?_, ?_⟩
    · ext j
      constructor
      · intro hj
        obtain ⟨hju, hj1⟩ := Finset.mem_inter.mp hj
        rcases Finset.mem_union.mp hju with h | h
        · exact h
        · exact absurd hj1 (Finset.disjoint_right.mp hd (hq2 h))
      · intro hj
        exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hj, hq1 hj⟩
    · ext j
      constructor
      · intro hj
        obtain ⟨hju, hj2⟩ := Finset.mem_inter.mp hj
        rcases Finset.mem_union.mp hju with h | h
        · exact absurd hj2 (Finset.disjoint_left.mp hd (hq1 h))
        · exact h
      · intro hj
        exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hj, hq2 hj⟩
  · intro T hT
    have hTS : T ⊆ S₁ ∪ S₂ := Finset.mem_powerset.mp hT
    have hun : T ∩ S₁ ∪ T ∩ S₂ = T := by
      ext j
      constructor
      · intro hj
        rcases Finset.mem_union.mp hj with h | h
        · exact (Finset.mem_inter.mp h).1
        · exact (Finset.mem_inter.mp h).1
      · intro hj
        rcases Finset.mem_union.mp (hTS hj) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hj, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hj, h⟩)
    dsimp only
    rw [hun]

/-- The complement of a split of a disjoint union splits as well. -/
theorem sdiff_union_split {S₁ S₂ T₁ T₂ : Finset B.Place} (hd : Disjoint S₁ S₂)
    (h1 : T₁ ⊆ S₁) (h2 : T₂ ⊆ S₂) :
    (S₁ ∪ S₂) \ (T₁ ∪ T₂) = (S₁ \ T₁) ∪ (S₂ \ T₂) := by
  classical
  ext j
  constructor
  · intro hj
    obtain ⟨hju, hjt⟩ := Finset.mem_sdiff.mp hj
    rcases Finset.mem_union.mp hju with h | h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨h, fun hc => hjt (Finset.mem_union_left _ hc)⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨h, fun hc => hjt (Finset.mem_union_right _ hc)⟩)
  · intro hj
    rcases Finset.mem_union.mp hj with h | h
    · obtain ⟨hjS, hjT⟩ := Finset.mem_sdiff.mp h
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hjS, ?_⟩
      intro hc
      rcases Finset.mem_union.mp hc with h' | h'
      · exact hjT h'
      · exact Finset.disjoint_left.mp hd hjS (h2 h')
    · obtain ⟨hjS, hjT⟩ := Finset.mem_sdiff.mp h
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hjS, ?_⟩
      intro hc
      rcases Finset.mem_union.mp hc with h' | h'
      · exact Finset.disjoint_right.mp hd hjS (h1 h')
      · exact hjT h'

/-- The main configuration of (21.5) for one pair of tuples: with
disjoint supports both the product and the splitting of the joint
support factor over the two tuples, which gives the four groups of
places -- the `s`-derivatives and the `t`-derivatives of each index. -/
theorem pair_main_factored {M N : ℕ} (c : Fin M → B.Place) (e : Fin N → B.Place)
    (hpure : ∀ j ∈ jointSupport B c e, multi c j = 0 ∨ multi e j = 0)
    (F : Finset B.Place → Finset B.Place → ℝ) :
    (∏ j ∈ jointSupport B c e,
        -((-coordLog B.J j.val)^(multi c j + multi e j)/(B.p j - 1))) *
      (∑ T ∈ (jointSupport B c e).powerset, F T (jointSupport B c e \ T))
      = ((∏ j ∈ support B c, -((-coordLog B.J j.val)^(multi c j)/(B.p j - 1))) *
          ∏ j ∈ support B e, -((-coordLog B.J j.val)^(multi e j)/(B.p j - 1))) *
        ∑ T₁ ∈ (support B c).powerset, ∑ T₂ ∈ (support B e).powerset,
          F (T₁ ∪ T₂) ((support B c \ T₁) ∪ (support B e \ T₂)) := by
  classical
  have hd := supports_disjoint B c e hpure
  rw [pure_prod_split B c e hpure]
  refine congrArg₂ (· * ·) rfl ?_
  rw [show jointSupport B c e = support B c ∪ support B e from rfl,
    split_subsets_disjoint B (support B c) (support B e) hd
      (fun T => F T ((support B c ∪ support B e) \ T))]
  refine Finset.sum_congr rfl fun T₁ hT₁ => Finset.sum_congr rfl fun T₂ hT₂ => ?_
  rw [sdiff_union_split B hd (Finset.mem_powerset.mp hT₁) (Finset.mem_powerset.mp hT₂)]

/-- A tuple is a pair of tuples once its coordinates are split in two:
the coordinates inside a set and those outside it. -/
theorem sum_split_tuple {n : ℕ} (K : Finset (Fin n)) (F : (Fin n → B.Place) → ℝ) :
    (∑ c : Fin n → B.Place, F c)
      = ∑ c₁ : {r : Fin n // r ∈ K} → B.Place, ∑ c₂ : {r : Fin n // r ∉ K} → B.Place,
          F (fun r => if h : r ∈ K then c₁ ⟨r, h⟩ else c₂ ⟨r, h⟩) := by
  classical
  have h1 : (∑ c : Fin n → B.Place, F c)
      = ∑ q : ({r : Fin n // r ∈ K} → B.Place) × ({r : Fin n // r ∉ K} → B.Place),
          F (fun r => if h : r ∈ K then q.1 ⟨r, h⟩ else q.2 ⟨r, h⟩) := by
    refine Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (fun r : Fin n => r ∈ K)
      (fun _ => B.Place)) _ _ fun c => ?_
    refine congrArg F (funext fun r => ?_)
    by_cases h : r ∈ K
    · rw [dif_pos h]
      rfl
    · rw [dif_neg h]
      rfl
  rw [h1, Fintype.sum_prod_type]

/-- A place of the support is the place of some coordinate. -/
theorem exists_of_mem_support {n : ℕ} (t : Fin n → B.Place) {j : B.Place}
    (hj : j ∈ support B t) : ∃ r, t r = j := by
  have h := (mem_support B t j).mp hj
  rw [mult_eq_multi, multi] at h
  obtain ⟨r, hr⟩ := Finset.card_ne_zero.mp h
  exact ⟨r, (Finset.mem_filter.mp hr).2⟩

/-- Splitting the support of one tuple between the two indices is the
same as splitting its coordinates, as long as no place is shared by the
two halves. -/
theorem split_tuple_subsets {M : ℕ} (c : Fin M → B.Place) (Φ : Finset B.Place → ℝ) :
    (∑ T ∈ (support B c).powerset, Φ T)
      = ∑ K ∈ (univ : Finset (Finset (Fin M))).filter
          (fun K => ∀ r ∈ K, ∀ r' ∉ K, c r ≠ c r'), Φ (Finset.image c K) := by
  classical
  refine Finset.sum_nbij' (fun T => univ.filter (fun r => c r ∈ T))
    (fun K => Finset.image c K) ?_ ?_ ?_ ?_ ?_
  · intro T _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr r' hr' => ?_⟩
    have h1 : c r ∈ T := (Finset.mem_filter.mp hr).2
    have h2 : c r' ∉ T := fun hc => hr' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    exact fun hc => h2 (hc ▸ h1)
  · intro K _
    refine Finset.mem_powerset.mpr fun j hj => ?_
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hj
    exact hr ▸ mem_support_self B c r
  · intro T hT
    have hTS : T ⊆ support B c := Finset.mem_powerset.mp hT
    ext j
    constructor
    · intro hj
      obtain ⟨r, hr, hrj⟩ := Finset.mem_image.mp hj
      exact hrj ▸ (Finset.mem_filter.mp hr).2
    · intro hj
      obtain ⟨r, hr⟩ := exists_of_mem_support B c (hTS hj)
      exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr ▸ hj⟩, hr⟩
  · intro K hK
    have hsep := (Finset.mem_filter.mp hK).2
    ext r
    constructor
    · intro hr
      obtain ⟨r'', hr'', hr''r⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hr).2
      by_contra hrK
      exact hsep r'' hr'' r hrK hr''r
    · intro hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_image.mpr ⟨r, hr, rfl⟩⟩
  · intro T hT
    have hTS : T ⊆ support B c := Finset.mem_powerset.mp hT
    have himg : Finset.image c (univ.filter (fun r => c r ∈ T)) = T := by
      ext j
      constructor
      · intro hj
        obtain ⟨r, hr, hrj⟩ := Finset.mem_image.mp hj
        exact hrj ▸ (Finset.mem_filter.mp hr).2
      · intro hj
        obtain ⟨r, hr⟩ := exists_of_mem_support B c (hTS hj)
        exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr ▸ hj⟩, hr⟩
    rw [himg]

/-- The sum over tuples and splittings of their support, read as a sum
over splittings of the coordinates with the places of the two halves
kept apart. -/
theorem sum_tuple_subsets_swap {M : ℕ} (Ψ : (Fin M → B.Place) → Finset B.Place → ℝ) :
    (∑ c : Fin M → B.Place, ∑ T ∈ (support B c).powerset, Ψ c T)
      = ∑ K : Finset (Fin M), ∑ c : Fin M → B.Place,
          (if ∀ r ∈ K, ∀ r' ∉ K, c r ≠ c r' then Ψ c (Finset.image c K) else 0) := by
  classical
  refine Eq.trans (Finset.sum_congr rfl fun c _ =>
    (split_tuple_subsets B c (Ψ c)).trans (Finset.sum_filter _ _)) ?_
  exact Finset.sum_comm

/-- The multiplicities of the tuple cut out by a set of coordinates. -/
theorem multi_restrict {M : ℕ} (K : Finset (Fin M)) (c : Fin M → B.Place)
    (e : {r : Fin M // r ∈ K} ≃ Fin K.card) (j : B.Place) :
    multi (fun r : Fin K.card => c (e.symm r).val) j
      = (K.filter (fun r => c r = j)).card := by
  classical
  rw [multi]
  refine Finset.card_bij (fun r _ => (e.symm r).val) ?_ ?_ ?_
  · intro r hr
    exact Finset.mem_filter.mpr ⟨(e.symm r).2, (Finset.mem_filter.mp hr).2⟩
  · intro r1 h1 r2 h2 heq
    have h : e.symm r1 = e.symm r2 := Subtype.ext heq
    simpa using congrArg e h
  · intro b hb
    obtain ⟨hbK, hbj⟩ := Finset.mem_filter.mp hb
    refine ⟨e ⟨b, hbK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simpa using hbj
    · simp

/-- Its support is the set of places that those coordinates cover. -/
theorem support_restrict {M : ℕ} (K : Finset (Fin M)) (c : Fin M → B.Place)
    (e : {r : Fin M // r ∈ K} ≃ Fin K.card) :
    support B (fun r : Fin K.card => c (e.symm r).val) = Finset.image c K := by
  classical
  ext j
  rw [mem_support, mult_eq_multi, multi_restrict B K c e j]
  constructor
  · intro h
    obtain ⟨r, hr⟩ := Finset.card_ne_zero.mp h
    obtain ⟨hrK, hrj⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_image.mpr ⟨r, hrK, hrj⟩
  · intro h
    obtain ⟨r, hrK, hrj⟩ := Finset.mem_image.mp h
    exact Finset.card_ne_zero.mpr ⟨r, Finset.mem_filter.mpr ⟨hrK, hrj⟩⟩

/-- Away from the places covered by a separated set of coordinates, the
multiplicities of the tuple are those of the other half. -/
theorem multi_split {M : ℕ} (K : Finset (Fin M)) (c : Fin M → B.Place)
    (e : {r : Fin M // r ∈ K} ≃ Fin K.card)
    (hsep : ∀ r ∈ K, ∀ r' ∉ K, c r ≠ c r') {j : B.Place} (hj : j ∈ Finset.image c K) :
    multi c j = multi (fun r : Fin K.card => c (e.symm r).val) j := by
  classical
  obtain ⟨r₀, hr₀K, hr₀j⟩ := Finset.mem_image.mp hj
  rw [multi, multi_restrict B K c e j]
  refine congrArg Finset.card (Finset.ext fun r => ?_)
  constructor
  · intro hr
    have hrj : c r = j := (Finset.mem_filter.mp hr).2
    refine Finset.mem_filter.mpr ⟨?_, hrj⟩
    by_contra hrK
    exact hsep r₀ hr₀K r hrK (hr₀j.trans hrj.symm)
  · intro hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩

/-- The support of a tuple is covered by the places of the two halves of
its coordinates. -/
theorem support_union_split {M : ℕ} (K : Finset (Fin M)) (c : Fin M → B.Place) :
    support B c = Finset.image c K ∪ Finset.image c (univ \ K) := by
  classical
  ext j
  constructor
  · intro hj
    obtain ⟨r, hr⟩ := exists_of_mem_support B c hj
    by_cases hrK : r ∈ K
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, hrK, hr⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrK⟩, hr⟩)
  · intro hj
    rcases Finset.mem_union.mp hj with h | h
    · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h
      exact hr ▸ mem_support_self B c r
    · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h
      exact hr ▸ mem_support_self B c r

/-- A separated set of coordinates covers places of its own. -/
theorem images_disjoint {M : ℕ} (K : Finset (Fin M)) (c : Fin M → B.Place)
    (hsep : ∀ r ∈ K, ∀ r' ∉ K, c r ≠ c r') :
    Disjoint (Finset.image c K) (Finset.image c (univ \ K)) := by
  classical
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  obtain ⟨r, hrK, hr⟩ := Finset.mem_image.mp hj1
  obtain ⟨r', hr', hr'j⟩ := Finset.mem_image.mp hj2
  exact hsep r hrK r' (Finset.mem_sdiff.mp hr').2 (hr.trans hr'j.symm)

/-- The pure product over the places of one half of the coordinates is
the pure product of the tuple those coordinates form. -/
theorem pure_prod_restrict {M : ℕ} (K : Finset (Fin M)) (c : Fin M → B.Place)
    (e : {r : Fin M // r ∈ K} ≃ Fin K.card)
    (hsep : ∀ r ∈ K, ∀ r' ∉ K, c r ≠ c r') :
    (∏ j ∈ Finset.image c K, -((-coordLog B.J j.val)^(multi c j)/(B.p j - 1)))
      = ∏ j ∈ support B (fun r : Fin K.card => c (e.symm r).val),
          -((-coordLog B.J j.val)^(multi (fun r : Fin K.card => c (e.symm r).val) j) /
            (B.p j - 1)) := by
  classical
  rw [support_restrict B K c e]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [multi_split B K c e hsep hj]

/-- The separation condition seen from the other half. -/
theorem sep_compl {M : ℕ} {K : Finset (Fin M)} {c : Fin M → B.Place}
    (hsep : ∀ r ∈ K, ∀ r' ∉ K, c r ≠ c r') :
    ∀ r ∈ univ \ K, ∀ r' ∉ univ \ K, c r ≠ c r' := by
  classical
  intro r hr r' hr'
  have h1 : r ∉ K := (Finset.mem_sdiff.mp hr).2
  have h2 : r' ∈ K := by
    by_contra hc
    exact hr' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩)
  exact fun hc => hsep r' h2 r h1 hc.symm

/-- The pure product of a tuple is the product of the pure products of
the two tuples its coordinates form, as long as the halves keep their
places apart. -/
theorem pure_prod_coords {M : ℕ} (K : Finset (Fin M)) (c : Fin M → B.Place)
    (e : {r : Fin M // r ∈ K} ≃ Fin K.card)
    (e' : {r : Fin M // r ∈ univ \ K} ≃ Fin (univ \ K).card)
    (hsep : ∀ r ∈ K, ∀ r' ∉ K, c r ≠ c r') :
    (∏ j ∈ support B c, -((-coordLog B.J j.val)^(multi c j)/(B.p j - 1)))
      = (∏ j ∈ support B (fun r : Fin K.card => c (e.symm r).val),
            -((-coordLog B.J j.val)^(multi (fun r : Fin K.card => c (e.symm r).val) j) /
              (B.p j - 1))) *
        ∏ j ∈ support B (fun r : Fin (univ \ K).card => c (e'.symm r).val),
            -((-coordLog B.J j.val)^
              (multi (fun r : Fin (univ \ K).card => c (e'.symm r).val) j) / (B.p j - 1)) := by
  classical
  rw [support_union_split B K c, Finset.prod_union (images_disjoint B K c hsep),
    pure_prod_restrict B K c e hsep]
  exact congrArg₂ (· * ·) rfl (pure_prod_restrict B (univ \ K) c e' (sep_compl B hsep))

/-- The pure product of a tuple: an inverse factor and a power of the
logarithm at each place of its support. -/
noncomputable def pureProd {M : ℕ} (c : Fin M → B.Place) : ℝ :=
  ∏ j ∈ support B c, -((-coordLog B.J j.val)^(multi c j)/(B.p j - 1))

/-- The shift a tuple contributes: the sum of the logarithms of the
places of its support. -/
noncomputable def shiftOf {M : ℕ} (c : Fin M → B.Place) : ℝ :=
  ∑ j ∈ support B c, coordLog B.J j.val

/-- One index of (21.5): the tuples of its `s`-derivatives and of its
`t`-derivatives, each place carrying its pure factor, and the test
function at the shift they produce. -/
noncomputable def sideFun (M N : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ q : (Fin M → B.Place) × (Fin N → B.Place),
    pureProd B q.1 * pureProd B q.2 * g (shiftOf B q.1 + shiftOf B q.2 + x)

theorem sideFun_nested (M N : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    sideFun B M N g x
      = ∑ c : Fin M → B.Place, ∑ e : Fin N → B.Place,
          pureProd B c * pureProd B e * g (shiftOf B c + shiftOf B e + x) := by
  rw [sideFun, Fintype.sum_prod_type]

/-- The atoms evaluate a finite sum term by term. -/
theorem eval_sum {α : Type} (A : Atoms) (s : Finset α) (F : α → ℝ → ℝ) :
    A.eval (fun x => ∑ k ∈ s, F k x) = ∑ k ∈ s, A.eval (F k) := by
  simp only [Atoms.eval, Finset.mul_sum]
  exact Finset.sum_comm

theorem eval_const_mul (A : Atoms) (r : ℝ) (F : ℝ → ℝ) :
    A.eval (fun x => r * F x) = r * A.eval F := by
  simp only [Atoms.eval, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem eval_sum_univ {α : Type} [Fintype α] (A : Atoms) (F : α → ℝ → ℝ) :
    A.eval (fun x => ∑ k, F k x) = ∑ k, A.eval (F k) :=
  eval_sum A univ F

/-- The product of the two indices of (21.5), evaluated at the common
indices: the four groups of places appear as four tuples, two for each
index. -/
theorem side_prod_eval (A : Atoms) (M₁ N₁ M₂ N₂ : ℕ) (g f : ℝ → ℝ) :
    A.eval (fun x => sideFun B M₁ N₁ g x * sideFun B M₂ N₂ f x)
      = ∑ q₁ : (Fin M₁ → B.Place) × (Fin N₁ → B.Place),
        ∑ q₂ : (Fin M₂ → B.Place) × (Fin N₂ → B.Place),
          (pureProd B q₁.1 * pureProd B q₁.2) * (pureProd B q₂.1 * pureProd B q₂.2) *
            A.eval (fun x => g (shiftOf B q₁.1 + shiftOf B q₁.2 + x) *
              f (shiftOf B q₂.1 + shiftOf B q₂.2 + x)) := by
  classical
  have hpt : ∀ x : ℝ, sideFun B M₁ N₁ g x * sideFun B M₂ N₂ f x
      = ∑ q₁ : (Fin M₁ → B.Place) × (Fin N₁ → B.Place),
        ∑ q₂ : (Fin M₂ → B.Place) × (Fin N₂ → B.Place),
          ((pureProd B q₁.1 * pureProd B q₁.2) * (pureProd B q₂.1 * pureProd B q₂.2)) *
            (g (shiftOf B q₁.1 + shiftOf B q₁.2 + x) *
              f (shiftOf B q₂.1 + shiftOf B q₂.2 + x)) := by
    intro x
    simp only [sideFun]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => by ring
  refine (congrArg A.eval (funext hpt)).trans ?_
  rw [eval_sum_univ]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  rw [eval_sum_univ]
  exact Finset.sum_congr rfl fun q₂ _ => eval_const_mul A _ _

/-- The sum over tuples of the pure products, grouped by the support:
each support contributes a sign, one inverse factor for each of its
primes, the combinatorial weight of the tuples it carries, and the test
function at the shift it produces.  This is the tuple form of the
grouping behind (21.4), now for an arbitrary function of the shift. -/
theorem pure_tuple_grouped {n : ℕ} (F : ℝ → ℝ) :
    (∑ t : Fin n → B.Place, pureProd B t * F (shiftOf B t))
      = (-1:ℝ)^n * ∑ S ∈ (univ : Finset B.Place).powerset,
          (-1:ℝ)^S.card * (∏ j ∈ S, 1/(B.p j - 1)) * surjSum B S n *
            F (∑ j ∈ S, coordLog B.J j.val) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
      (t := (univ : Finset B.Place).powerset) (g := fun t : Fin n → B.Place => support B t)
      (fun t _ => Finset.mem_powerset.mpr (Finset.subset_univ _)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hfib : ∀ t ∈ (univ : Finset (Fin n → B.Place)).filter
      (fun t => support B t = S),
      pureProd B t * F (shiftOf B t)
        = ((-1:ℝ)^n * (-1:ℝ)^S.card * (∏ j ∈ S, 1/(B.p j - 1)) *
            F (∑ j ∈ S, coordLog B.J j.val)) * (∏ i, coordLog B.J (t i).val) := by
    intro t ht
    have hS : support B t = S := (Finset.mem_filter.mp ht).2
    have hsum : (∑ j ∈ S, multi t j) = n := by
      rw [← hS]
      refine Eq.trans ?_ (mult_sum B t)
      exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
        simpa [mem_support, mult_eq_multi] using hj
    have hprod : (∏ j ∈ S, coordLog B.J j.val ^ multi t j)
        = ∏ i, coordLog B.J (t i).val := by
      rw [← hS]
      exact prod_mult_pow B t (fun j => coordLog B.J j.val)
    rw [pureProd, shiftOf, hS, pure_prod_sign B (multi t) S, hsum, hprod]
    ring
  refine (Finset.sum_congr rfl hfib).trans ?_
  rw [← Finset.mul_sum, surjSum]
  ring

/-- A sum over tuples of length `m+n` is a sum over pairs of tuples. -/
theorem sum_append {m n : ℕ} (F : (Fin (m+n) → B.Place) → ℝ) :
    (∑ t : Fin (m+n) → B.Place, F t)
      = ∑ q : (Fin m → B.Place) × (Fin n → B.Place), F (Fin.append q.1 q.2) :=
  (Fintype.sum_equiv (Fin.appendEquiv m n) (fun q => F (Fin.append q.1 q.2)) F
    (fun _ => rfl)).symm

/-- The multiplicities of a concatenation add. -/
theorem multi_append {m n : ℕ} (c : Fin m → B.Place) (e : Fin n → B.Place) (j : B.Place) :
    multi (Fin.append c e) j = multi c j + multi e j := by
  classical
  simp only [multi, Finset.card_filter]
  rw [Fin.sum_univ_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun i _ => ?_)
  · rw [Fin.append_left]
  · rw [Fin.append_right]

/-- The support of a concatenation is the union of the supports. -/
theorem support_append {m n : ℕ} (c : Fin m → B.Place) (e : Fin n → B.Place) :
    support B (Fin.append c e) = support B c ∪ support B e := by
  classical
  ext j
  simp only [mem_support, mult_eq_multi, multi_append, Finset.mem_union, ne_eq,
    Nat.add_eq_zero, not_and_or]

/-- With disjoint supports the shift of a concatenation is the sum of
the shifts. -/
theorem shiftOf_append {m n : ℕ} (c : Fin m → B.Place) (e : Fin n → B.Place)
    (hd : support B c ∩ support B e = ∅) :
    shiftOf B (Fin.append c e) = shiftOf B c + shiftOf B e := by
  classical
  rw [shiftOf, shiftOf, shiftOf, support_append,
    Finset.sum_union (Finset.disjoint_iff_inter_eq_empty.mpr hd)]

/-- With disjoint supports the pure product of a concatenation is the
product of the pure products. -/
theorem pureProd_append {m n : ℕ} (c : Fin m → B.Place) (e : Fin n → B.Place)
    (hd : support B c ∩ support B e = ∅) :
    pureProd B (Fin.append c e) = pureProd B c * pureProd B e := by
  classical
  have hdis := Finset.disjoint_iff_inter_eq_empty.mpr hd
  rw [pureProd, pureProd, pureProd, support_append, Finset.prod_union hdis]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j hj => ?_)
    (Finset.prod_congr rfl fun j hj => ?_)
  · have h0 : multi e j = 0 := by
      by_contra hc
      exact (Finset.disjoint_left.mp hdis hj) ((mem_support B e j).mpr
        (by simpa [mult_eq_multi] using hc))
    rw [multi_append, h0, Nat.add_zero]
  · have h0 : multi c j = 0 := by
      by_contra hc
      exact (Finset.disjoint_right.mp hdis hj) ((mem_support B c j).mpr
        (by simpa [mult_eq_multi] using hc))
    rw [multi_append, h0, Nat.zero_add]

/-- One index of (21.5) read as a single tuple: the object of (21.4) at
the total order. -/
noncomputable def tupleFun (n : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ t : Fin n → B.Place, pureProd B t * g (shiftOf B t + x)

/-- One index of (21.5) is the object of (21.4) at the total order, up
to the pairs of tuples that share a place. -/
theorem side_eq_tuple (M N : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    sideFun B M N g x
      = tupleFun B (M+N) g x
        + ∑ q ∈ (univ : Finset ((Fin M → B.Place) × (Fin N → B.Place))).filter
            (fun q => ¬ (support B q.1 ∩ support B q.2 = ∅)),
            (pureProd B q.1 * pureProd B q.2 * g (shiftOf B q.1 + shiftOf B q.2 + x)
              - pureProd B (Fin.append q.1 q.2) * g (shiftOf B (Fin.append q.1 q.2) + x)) := by
  classical
  rw [sideFun, tupleFun, sum_append B (fun t => pureProd B t * g (shiftOf B t + x))]
  set A : (Fin M → B.Place) × (Fin N → B.Place) → ℝ := fun q =>
    pureProd B q.1 * pureProd B q.2 * g (shiftOf B q.1 + shiftOf B q.2 + x) with hAdef
  set C : (Fin M → B.Place) × (Fin N → B.Place) → ℝ := fun q =>
    pureProd B (Fin.append q.1 q.2) * g (shiftOf B (Fin.append q.1 q.2) + x) with hCdef
  have hA : ∑ q ∈ univ.filter (fun q => support B q.1 ∩ support B q.2 = ∅), A q
      = ∑ q ∈ univ.filter (fun q => support B q.1 ∩ support B q.2 = ∅), C q :=
    Finset.sum_congr rfl fun q hq => by
      have hd := (Finset.mem_filter.mp hq).2
      rw [hAdef, hCdef]
      dsimp only
      rw [pureProd_append B q.1 q.2 hd, shiftOf_append B q.1 q.2 hd]
  have hsplitA := (Finset.sum_filter_add_sum_filter_not
    (univ : Finset ((Fin M → B.Place) × (Fin N → B.Place)))
    (fun q => support B q.1 ∩ support B q.2 = ∅) A).symm
  have hsplitC := (Finset.sum_filter_add_sum_filter_not
    (univ : Finset ((Fin M → B.Place) × (Fin N → B.Place)))
    (fun q => support B q.1 ∩ support B q.2 = ∅) C).symm
  rw [hsplitA, hsplitC, hA, Finset.sum_sub_distrib]
  ring

/-- Shifting the function of a nested prime sum shifts its base point. -/
theorem nestedPrime_shift : ∀ (cs : List ℕ) (F : ℝ → ℝ) (x y : ℝ),
    nestedPrime B cs (fun u => F (u + x)) y = nestedPrime B cs F (y + x) := by
  intro cs
  induction cs with
  | nil => intro F x y; rfl
  | cons c cs ih =>
    intro F x y
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih F x (y + coordLog B.J j.val),
      show y + coordLog B.J j.val + x = y + x + coordLog B.J j.val from by ring]

/-- The same for the iterated shift integrals. -/
theorem nestedInt_shift (a : ℝ) : ∀ (cs : List ℕ) (F : ℝ → ℝ) (x y : ℝ),
    nestedInt a cs (fun u => F (u + x)) y = nestedInt a cs F (y + x) := by
  intro cs
  induction cs with
  | nil => intro F x y; rfl
  | cons c cs ih =>
    intro F x y
    have hpt : ∀ t : ℝ, t^c * nestedInt a cs (fun u => F (u + x)) (y + t)
        = t^c * nestedInt a cs F (y + x + t) := by
      intro t
      rw [ih F x (y + t), show y + t + x = y + x + t from by ring]
    show shiftPow a c (nestedInt a cs (fun u => F (u + x))) y
      = shiftPow a c (nestedInt a cs F) (y + x)
    simp only [shiftPow, hpt]

/-- The object of one index of (21.5), written as nested prime sums at
the base point `x`, less the tuples with a repeated place.  This is
`group_to_nested` carried out at every support size. -/
theorem tuple_nested (n : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    tupleFun B n g x
      = (-1:ℝ)^n * ∑ s ∈ Finset.range (n+1), ((-1:ℝ)^s / (s.factorial : ℝ)) *
          ((∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0),
              (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
                nestedPrime B (List.ofFn (fun r => c r - 1)) g x)
            - ∑ t ∈ (univ : Finset (Fin s → B.Place)).filter
                (fun t => ¬ Function.Injective t),
              (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter
                  (fun c => ∀ r, c r ≠ 0),
                (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
                  ((∏ r, coordLog B.J (t r).val ^ c r / (B.p (t r) - 1)) *
                    g ((∑ r, coordLog B.J (t r).val) + x)))) := by
  classical
  have hzero : ∀ S : Finset B.Place, n < S.card →
      (-1:ℝ)^S.card * (∏ j ∈ S, 1/(B.p j - 1)) * surjSum B S n *
        (fun u => g (u + x)) (∑ j ∈ S, coordLog B.J j.val) = 0 := by
    intro S hS
    simp only [surjSum_multinomial, multiTerm_eq_zero_of_card_lt B S hS, mul_zero, zero_mul]
  rw [tupleFun]
  rw [show (∑ t : Fin n → B.Place, pureProd B t * g (shiftOf B t + x))
      = ∑ t : Fin n → B.Place, pureProd B t * (fun u => g (u + x)) (shiftOf B t) from rfl,
    pure_tuple_grouped B (fun u => g (u + x)), powerset_to_sizes B n _ hzero]
  refine congrArg (fun z => (-1:ℝ)^n * z) (Finset.sum_congr rfl fun s _ => ?_)
  have hs : ((s.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hgn := group_to_nested B (fun u => g (u + x)) s n
  simp only [nestedPrime_shift, zero_add] at hgn
  have hcan : ((-1:ℝ)^s / (s.factorial : ℝ)) * (s.factorial : ℝ) = (-1:ℝ)^s := by
    field_simp
  rw [← hgn, ← mul_assoc, hcan, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [(Finset.mem_powersetCard.mp hS).2, surjSum_multinomial]
  ring

/-- The tuples with a repeated place, bounded by the same sums with the
test function replaced by its bound.  The bound does not depend on the
base point, which is what makes the limit of one index of (21.5)
uniform in it. -/
theorem non_inj_abs_le (s n : ℕ) {g : ℝ → ℝ} {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ y, 0 ≤ y → |g y| ≤ G) {x : ℝ} (hx : 0 ≤ x) :
    |∑ t ∈ (univ : Finset (Fin s → B.Place)).filter (fun t => ¬ Function.Injective t),
        (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0),
          (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
            ((∏ r, coordLog B.J (t r).val ^ c r / (B.p (t r) - 1)) *
              g ((∑ r, coordLog B.J (t r).val) + x)))|
      ≤ G * ∑ t ∈ (univ : Finset (Fin s → B.Place)).filter
          (fun t => ¬ Function.Injective t),
          (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0),
            (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
              ((∏ r, coordLog B.J (t r).val ^ c r / (B.p (t r) - 1)) * 1)) := by
  classical
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have hP : (0:ℝ) ≤ ∏ r, coordLog B.J (t r).val ^ c r / (B.p (t r) - 1) :=
    Finset.prod_nonneg fun r _ => div_nonneg
      (pow_nonneg (coordLog_place_nonneg B (t r)) _) (place_sub_pos B (t r)).le
  have hm : (0:ℝ) ≤ (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) := Nat.cast_nonneg _
  have hσ : (0:ℝ) ≤ (∑ r, coordLog B.J (t r).val) + x :=
    add_nonneg (Finset.sum_nonneg fun r _ => coordLog_place_nonneg B (t r)) hx
  have h1 : |(Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
        ((∏ r, coordLog B.J (t r).val ^ c r / (B.p (t r) - 1)) *
          g ((∑ r, coordLog B.J (t r).val) + x))|
      = (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
        ((∏ r, coordLog B.J (t r).val ^ c r / (B.p (t r) - 1)) *
          |g ((∑ r, coordLog B.J (t r).val) + x)|) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hm, abs_of_nonneg hP]
  rw [h1]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hG _ hσ) hP) hm) (by ring)

/-- The limit of one index of (21.5): the alternating sum over support
sizes of the iterated shift integrals over the compositions. -/
noncomputable def tupleInt (a : ℝ) (n : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (-1:ℝ)^n * ∑ s ∈ Finset.range (n+1), ((-1:ℝ)^s / (s.factorial : ℝ)) *
    ∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0),
      (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
        nestedInt a (List.ofFn (fun r => c r - 1)) g x

/-- The arithmetic of one support size: a factor of absolute value at
most one, a nested part close to its limit and a small remainder. -/
theorem size_diff_bound {A T R I ε : ℝ} (hA : |A| ≤ 1) (hT : |T - I| ≤ ε)
    (hR : |R| ≤ ε) : |A * (T - R) - A * I| ≤ 2 * ε := by
  have h1 : A * (T - R) - A * I = A * ((T - I) - R) := by ring
  have h2 : |(T - I) - R| ≤ ε + ε := by
    have h3 := abs_add (T - I) (-R)
    rw [abs_neg] at h3
    refine (le_of_eq ?_).trans (h3.trans (add_le_add hT hR))
    rw [sub_eq_add_neg]
  rw [h1, abs_mul]
  refine (mul_le_mul hA h2 (abs_nonneg _) zero_le_one).trans (le_of_eq ?_)
  ring

/-- The sum over pairs of tuples of the pure products, grouped by the
two supports separately.  The `s`-levels and the `t`-levels stay apart,
which is what the factors `(1+sJ)` and `(1+tJ)` of the manuscript
require. -/
theorem pure_pair_grouped {M N : ℕ} (F : ℝ → ℝ) :
    (∑ q : (Fin M → B.Place) × (Fin N → B.Place),
        pureProd B q.1 * pureProd B q.2 * F (shiftOf B q.1 + shiftOf B q.2))
      = (-1:ℝ)^(M+N) * ∑ S₁ ∈ (univ : Finset B.Place).powerset,
          ∑ S₂ ∈ (univ : Finset B.Place).powerset,
            ((-1:ℝ)^(S₁.card + S₂.card) * ((∏ j ∈ S₁, 1/(B.p j - 1)) *
              (∏ j ∈ S₂, 1/(B.p j - 1))) * (surjSum B S₁ M * surjSum B S₂ N) *
              F ((∑ j ∈ S₁, coordLog B.J j.val) + ∑ j ∈ S₂, coordLog B.J j.val)) := by
  classical
  rw [Fintype.sum_prod_type]
  have hinner : ∀ c : Fin M → B.Place,
      (∑ e : Fin N → B.Place,
          pureProd B c * pureProd B e * F (shiftOf B c + shiftOf B e))
        = (-1:ℝ)^N * (pureProd B c * ∑ S₂ ∈ (univ : Finset B.Place).powerset,
            (-1:ℝ)^S₂.card * (∏ j ∈ S₂, 1/(B.p j - 1)) * surjSum B S₂ N *
              F (shiftOf B c + ∑ j ∈ S₂, coordLog B.J j.val)) := by
    intro c
    have h1 : (∑ e : Fin N → B.Place,
          pureProd B c * pureProd B e * F (shiftOf B c + shiftOf B e))
        = pureProd B c * ∑ e : Fin N → B.Place,
            pureProd B e * F (shiftOf B c + shiftOf B e) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [h1, pure_tuple_grouped B (fun u => F (shiftOf B c + u))]
    ring
  refine Eq.trans (Finset.sum_congr rfl fun c _ => hinner c) ?_
  rw [← Finset.mul_sum, pure_tuple_grouped B (fun u => ∑ S₂ ∈
    (univ : Finset B.Place).powerset, (-1:ℝ)^S₂.card * (∏ j ∈ S₂, 1/(B.p j - 1)) *
      surjSum B S₂ N * F (u + ∑ j ∈ S₂, coordLog B.J j.val))]
  simp only [Finset.mul_sum, Finset.sum_mul, pow_add]
  exact Finset.sum_congr rfl fun S₁ _ => Finset.sum_congr rfl fun S₂ _ => by ring

/-- One index of (21.5) is the object of (21.4) at the order of its
`s`-derivatives, applied to the object of its `t`-derivatives.  This is
the form the limit is taken in: the inner object converges uniformly in
its base point, and the outer one is a nested sum whose levels have
bounded total weight. -/
theorem side_eq_tuple_tuple (M N : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    sideFun B M N g x = tupleFun B M (fun y => tupleFun B N g (y + x)) 0 := by
  rw [sideFun_nested, tupleFun]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [tupleFun, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [show shiftOf B e + (shiftOf B c + 0 + x) = shiftOf B c + shiftOf B e + x from by ring]
  ring

/-- One index of (21.5) with the base point carried by the outer object:
the cleanest form, since the inner function no longer depends on it. -/
theorem side_eq_tuple_base (M N : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    sideFun B M N g x = tupleFun B M (tupleFun B N g) x := by
  rw [sideFun_nested, tupleFun]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [tupleFun, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [show shiftOf B e + (shiftOf B c + x) = shiftOf B c + shiftOf B e + x from by ring]
  ring

/-- The object of (21.4) is linear in its function. -/
theorem tupleFun_sub (n : ℕ) (F₁ F₂ : ℝ → ℝ) (x : ℝ) :
    tupleFun B n (fun y => F₁ y - F₂ y) x = tupleFun B n F₁ x - tupleFun B n F₂ x := by
  rw [tupleFun, tupleFun, tupleFun, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- The total weight of one size of the expansion: with every level of
total weight at most `w`, the tuples of that size weigh at most `w^s`.
This is `tuple_term_sum` read through `nestedPrime_abs_le_nonneg`. -/
theorem tuple_weight_le {w : ℝ} (hw : 0 ≤ w) {s : ℕ} (c : Fin s → ℕ) (hc : ∀ r, c r ≠ 0)
    (hlev : ∀ r : Fin s, (∑ j : B.Place,
      coordLog B.J j.val ^ (c r) / (B.p j - 1)) ≤ w) :
    (∑ t : Fin s → B.Place,
      (∏ r, coordLog B.J (t r).val ^ c r / (B.p (t r) - 1)) * 1) ≤ w^s := by
  rw [tuple_term_sum B (fun _ => (1:ℝ)) c hc]
  refine le_trans (le_abs_self _) ?_
  have hlen : (List.ofFn (fun r : Fin s => c r - 1)).length = s := List.length_ofFn
  have hone : ∀ y : ℝ, 0 ≤ y → |(1:ℝ)| ≤ 1 := fun _ _ => by simp
  have hcs : ∀ m ∈ List.ofFn (fun r : Fin s => c r - 1),
      (∑ j : B.Place, coordLog B.J j.val ^ (m+1) / (B.p j - 1)) ≤ w := by
    intro m hmem
    obtain ⟨r, hr⟩ := List.mem_ofFn.mp hmem
    have hm1 : m + 1 = c r := by
      rw [← hr]
      exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (hc r))
    rw [hm1]
    exact hlev r
  have h := nestedPrime_abs_le_nonneg B (F := fun _ => (1:ℝ)) (M := 1) (w := w)
    hone hw (List.ofFn (fun r : Fin s => c r - 1)) hcs 0 le_rfl
  rwa [hlen, mul_one] at h

/-- One size of the expansion of the object of (21.4) is bounded by the
total weight of its levels times the supremum of the function: the main
part by `nestedPrime_abs_le_nonneg`, the part with a repeated place by
`non_inj_abs_le` and `tuple_weight_le`. -/
theorem tuple_size_abs_le {w G : ℝ} (hw : 0 ≤ w) (hG0 : 0 ≤ G) {F : ℝ → ℝ}
    (hF : ∀ y, 0 ≤ y → |F y| ≤ G) {x : ℝ} (hx : 0 ≤ x) (s n : ℕ)
    (hlev : ∀ m, m ≤ n → (∑ j : B.Place,
      coordLog B.J j.val ^ (m+1) / (B.p j - 1)) ≤ w) :
    |(∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
          nestedPrime B (List.ofFn (fun r => c r - 1)) F x)
        - ∑ t ∈ (univ : Finset (Fin s → B.Place)).filter
            (fun t => ¬ Function.Injective t),
            (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
              ((∏ r, coordLog B.J (t r).val ^ c r / (B.p (t r) - 1)) *
                F ((∑ r, coordLog B.J (t r).val) + x)))|
      ≤ 2 * ((∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), (Nat.multinomial (univ : Finset (Fin s)) c : ℝ)) * w^s) * G := by
  classical
  have hcr : ∀ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), ∀ r : Fin s, c r ≤ n ∧ c r ≠ 0 := by
    intro c hc r
    have h2 := (Finset.mem_filter.mp hc).2
    have h1 := (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hc).1).1
    refine ⟨?_, h2 r⟩
    calc c r ≤ ∑ i : Fin s, c i :=
          Finset.single_le_sum (f := c) (fun i _ => Nat.zero_le _) (mem_univ r)
      _ = n := h1
  have hcs : ∀ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0),
      ∀ m ∈ List.ofFn (fun r : Fin s => c r - 1),
        (∑ j : B.Place, coordLog B.J j.val ^ (m+1) / (B.p j - 1)) ≤ w := by
    intro c hc m hmem
    obtain ⟨r, hr⟩ := List.mem_ofFn.mp hmem
    obtain ⟨hle, _⟩ := hcr c hc r
    have hr' : c r - 1 = m := hr
    exact hlev m (by omega)
  have hP : |∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
      nestedPrime B (List.ofFn (fun r => c r - 1)) F x|
      ≤ (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), (Nat.multinomial (univ : Finset (Fin s)) c : ℝ)) * w^s * G := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hstep : ∀ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0),
        |(Nat.multinomial (univ : Finset (Fin s)) c : ℝ) * nestedPrime B (List.ofFn (fun r => c r - 1)) F x|
          ≤ (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) * (w^s * G) := by
      intro c hc
      rw [abs_mul, Nat.abs_cast]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h := nestedPrime_abs_le_nonneg B hF hw
        (List.ofFn (fun r : Fin s => c r - 1)) (hcs c hc) x hx
      rwa [List.length_ofFn] at h
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [← Finset.sum_mul]
    exact le_of_eq (by ring)
  have hR : |∑ t ∈ (univ : Finset (Fin s → B.Place)).filter
        (fun t => ¬ Function.Injective t),
        (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
          ((∏ r, coordLog B.J (t r).val ^ c r / (B.p (t r) - 1)) *
            F ((∑ r, coordLog B.J (t r).val) + x)))|
      ≤ (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), (Nat.multinomial (univ : Finset (Fin s)) c : ℝ)) * w^s * G := by
    refine (non_inj_abs_le B s n hG0 hF hx).trans ?_
    have hmass : (∑ t ∈ (univ : Finset (Fin s → B.Place)).filter
          (fun t => ¬ Function.Injective t),
          (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
            ((∏ r, coordLog B.J (t r).val ^ c r / (B.p (t r) - 1)) * 1)))
        ≤ (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), (Nat.multinomial (univ : Finset (Fin s)) c : ℝ)) * w^s := by
      have hsub : (∑ t ∈ (univ : Finset (Fin s → B.Place)).filter
            (fun t => ¬ Function.Injective t),
            (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
              ((∏ r, coordLog B.J (t r).val ^ c r / (B.p (t r) - 1)) * 1)))
          ≤ ∑ t : Fin s → B.Place,
              (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
                ((∏ r, coordLog B.J (t r).val ^ c r / (B.p (t r) - 1)) * 1)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro t _ _
        refine Finset.sum_nonneg fun c _ => ?_
        have : (0:ℝ) ≤ ∏ r, coordLog B.J (t r).val ^ c r / (B.p (t r) - 1) :=
          Finset.prod_nonneg fun r _ =>
            div_nonneg (pow_nonneg (coordLog_place_nonneg B (t r)) _)
              (place_sub_pos B (t r)).le
        positivity
      refine hsub.trans ?_
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum ?_).trans_eq (Finset.sum_mul _ _ _).symm
      intro c hc
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact tuple_weight_le B hw c (fun r => (hcr c hc r).2)
        (fun r => by
          have hle := (hcr c hc r).1
          have h0 := (hcr c hc r).2
          have hstep := hlev (c r - 1) (by omega)
          rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)] at hstep)
    calc G * (∑ t ∈ (univ : Finset (Fin s → B.Place)).filter
          (fun t => ¬ Function.Injective t),
          (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
            ((∏ r, coordLog B.J (t r).val ^ c r / (B.p (t r) - 1)) * 1)))
        ≤ G * ((∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), (Nat.multinomial (univ : Finset (Fin s)) c : ℝ)) * w^s) :=
          mul_le_mul_of_nonneg_left hmass hG0
      _ = (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), (Nat.multinomial (univ : Finset (Fin s)) c : ℝ)) * w^s * G := by ring
  calc |(∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
          nestedPrime B (List.ofFn (fun r => c r - 1)) F x)
        - ∑ t ∈ (univ : Finset (Fin s → B.Place)).filter
            (fun t => ¬ Function.Injective t),
            (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
              ((∏ r, coordLog B.J (t r).val ^ c r / (B.p (t r) - 1)) *
                F ((∑ r, coordLog B.J (t r).val) + x)))|
      ≤ |∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
            nestedPrime B (List.ofFn (fun r => c r - 1)) F x|
          + |∑ t ∈ (univ : Finset (Fin s → B.Place)).filter
              (fun t => ¬ Function.Injective t),
              (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
                ((∏ r, coordLog B.J (t r).val ^ c r / (B.p (t r) - 1)) *
                  F ((∑ r, coordLog B.J (t r).val) + x)))| := abs_sub _ _
    _ ≤ 2 * ((∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), (Nat.multinomial (univ : Finset (Fin s)) c : ℝ)) * w^s) * G := by
        have := hP
        have := hR
        linarith

/-- The shift of a tuple is nonnegative. -/
theorem shiftOf_nonneg {n : ℕ} (t : Fin n → B.Place) : 0 ≤ shiftOf B t :=
  Finset.sum_nonneg fun j _ => coordLog_place_nonneg B j

/-- A test function vanishing from `c` on makes the object of (21.4)
vanish from `c` on: every shift is nonnegative. -/
theorem tupleFun_vanish {n : ℕ} {g : ℝ → ℝ} {c : ℝ} (hg : ∀ y, c ≤ y → g y = 0)
    (x : ℝ) (hx : c ≤ x) : tupleFun B n g x = 0 := by
  rw [tupleFun]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [hg (shiftOf B t + x) (by linarith [shiftOf_nonneg B t])]
  ring

/-- A function vanishing from `c` on makes every nested integral vanish
from `c` on: the integration variable only moves the point up. -/
theorem nestedInt_vanish (a : ℝ) (ha : 0 < a) {F : ℝ → ℝ} {c : ℝ}
    (hF : ∀ y, c ≤ y → F y = 0) :
    ∀ (cs : List ℕ) (x : ℝ), c ≤ x → nestedInt a cs F x = 0 := by
  intro cs
  induction cs with
  | nil => intro x hx; exact hF x hx
  | cons m cs ih =>
    intro x hx
    rw [nestedInt, shiftPow]
    have hzero : Set.EqOn (fun t => t^m * nestedInt a cs F (x + t))
        (fun _ => (0:ℝ)) (Set.uIcc (0:ℝ) a) := by
      intro t ht
      have ht' : t ∈ Set.Icc (0:ℝ) a := by rwa [Set.uIcc_of_le ha.le] at ht
      show t^m * nestedInt a cs F (x + t) = 0
      rw [ih (x + t) (by linarith [ht'.1])]
      ring
    rw [intervalIntegral.integral_congr hzero]
    simp

/-- The limit object of (21.4) is smooth. -/
theorem tupleInt_smooth (a : ℝ) (n : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (tupleInt a n g) := by
  have h : ∀ cs : List ℕ, ContDiff ℝ ∞ (fun x => nestedInt a cs g x) :=
    fun cs => nestedInt_smooth a cs g hg
  unfold tupleInt
  exact contDiff_const.mul (ContDiff.sum fun s _ => contDiff_const.mul
    (ContDiff.sum fun c _ => contDiff_const.mul (h _)))

/-- The limit object of (21.4) vanishes where the test function does. -/
theorem tupleInt_vanish (a : ℝ) (ha : 0 < a) {g : ℝ → ℝ} {c : ℝ}
    (hg : ∀ y, c ≤ y → g y = 0) (n : ℕ) (x : ℝ) (hx : c ≤ x) :
    tupleInt a n g x = 0 := by
  rw [tupleInt]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun s _ => ?_)
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun cc _ => ?_)
  rw [nestedInt_vanish a ha hg _ x hx]
  ring

/-- The limit object of (21.4) is itself a test function on the same
window, so it may be fed to the outer object of one index of (21.5). -/
theorem tupleInt_test (a : ℝ) (ha : 0 < a) {g : ℝ → ℝ} (hg : Rank.Test a g) (n : ℕ) :
    Rank.Test a (tupleInt a n g) := by
  obtain ⟨hsm, c, hca, hvan⟩ := hg
  exact ⟨tupleInt_smooth a n hsm, c, hca, fun x hx => tupleInt_vanish a ha hvan n x hx⟩

/-- The pure product of a tuple splits along a separated set of
coordinates, in the packaging of `pureProd`. -/
theorem pureProd_coords {M : ℕ} (K : Finset (Fin M)) (c : Fin M → B.Place)
    (hsep : ∀ r ∈ K, ∀ r' ∉ K, c r ≠ c r') :
    pureProd B c
      = pureProd B (fun r : Fin K.card => c (K.equivFin.symm r).val) *
        pureProd B (fun r : Fin (univ \ K).card => c ((univ \ K).equivFin.symm r).val) := by
  rw [pureProd, pureProd, pureProd]
  exact pure_prod_coords B K c K.equivFin (univ \ K).equivFin hsep

/-- The shift of a restricted tuple is the shift of the places its
coordinates occupy. -/
theorem shiftOf_restrict {M : ℕ} (K : Finset (Fin M)) (c : Fin M → B.Place) :
    shiftOf B (fun r : Fin K.card => c (K.equivFin.symm r).val)
      = ∑ j ∈ Finset.image c K, coordLog B.J j.val := by
  rw [shiftOf, support_restrict B K c K.equivFin]

/-- What the complementary coordinates occupy is what the support loses
to the chosen ones. -/
theorem support_sdiff_image {M : ℕ} (K : Finset (Fin M)) (c : Fin M → B.Place)
    (hsep : ∀ r ∈ K, ∀ r' ∉ K, c r ≠ c r') :
    support B c \ Finset.image c K = Finset.image c (univ \ K) := by
  rw [support_union_split B K c]
  exact Finset.union_sdiff_cancel_left (images_disjoint B K c hsep)

/-- **One configuration of (21.5), split into its four groups.**  The
division of the two supports between the two indices becomes a division
of the coordinates of the two tuples, and the pure product of each tuple
becomes the product of the pure products of its halves.  The gate keeps
the halves of one tuple from sharing a place, which is what makes the
inverse factors split evenly. -/
theorem config_split {Mn Nn : ℕ} (c : Fin Mn → B.Place) (e : Fin Nn → B.Place)
    (Φ : ℝ → ℝ → ℝ) :
    pureProd B c * pureProd B e *
        (∑ T₁ ∈ (support B c).powerset, ∑ T₂ ∈ (support B e).powerset,
          Φ ((∑ j ∈ T₁, coordLog B.J j.val) + ∑ j ∈ T₂, coordLog B.J j.val)
            ((∑ j ∈ support B c \ T₁, coordLog B.J j.val)
              + ∑ j ∈ support B e \ T₂, coordLog B.J j.val))
      = ∑ K₁ ∈ (univ : Finset (Finset (Fin Mn))).filter
            (fun K => ∀ r ∈ K, ∀ r' ∉ K, c r ≠ c r'),
          ∑ K₂ ∈ (univ : Finset (Finset (Fin Nn))).filter
            (fun K => ∀ r ∈ K, ∀ r' ∉ K, e r ≠ e r'),
            (pureProd B (fun r : Fin K₁.card => c (K₁.equivFin.symm r).val) *
                pureProd B (fun r : Fin K₂.card => e (K₂.equivFin.symm r).val)) *
              (pureProd B (fun r : Fin (univ \ K₁).card =>
                    c ((univ \ K₁).equivFin.symm r).val) *
                pureProd B (fun r : Fin (univ \ K₂).card =>
                    e ((univ \ K₂).equivFin.symm r).val)) *
              Φ (shiftOf B (fun r : Fin K₁.card => c (K₁.equivFin.symm r).val)
                  + shiftOf B (fun r : Fin K₂.card => e (K₂.equivFin.symm r).val))
                (shiftOf B (fun r : Fin (univ \ K₁).card =>
                    c ((univ \ K₁).equivFin.symm r).val)
                  + shiftOf B (fun r : Fin (univ \ K₂).card =>
                    e ((univ \ K₂).equivFin.symm r).val)) := by
  classical
  rw [split_tuple_subsets B c (fun T₁ => ∑ T₂ ∈ (support B e).powerset,
      Φ ((∑ j ∈ T₁, coordLog B.J j.val) + ∑ j ∈ T₂, coordLog B.J j.val)
        ((∑ j ∈ support B c \ T₁, coordLog B.J j.val)
          + ∑ j ∈ support B e \ T₂, coordLog B.J j.val)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun K₁ hK₁ => ?_
  have hsep₁ : ∀ r ∈ K₁, ∀ r' ∉ K₁, c r ≠ c r' := (Finset.mem_filter.mp hK₁).2
  rw [split_tuple_subsets B e (fun T₂ =>
      Φ ((∑ j ∈ Finset.image c K₁, coordLog B.J j.val) + ∑ j ∈ T₂, coordLog B.J j.val)
        ((∑ j ∈ support B c \ Finset.image c K₁, coordLog B.J j.val)
          + ∑ j ∈ support B e \ T₂, coordLog B.J j.val)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun K₂ hK₂ => ?_
  have hsep₂ : ∀ r ∈ K₂, ∀ r' ∉ K₂, e r ≠ e r' := (Finset.mem_filter.mp hK₂).2
  rw [pureProd_coords B K₁ c hsep₁, pureProd_coords B K₂ e hsep₂,
    shiftOf_restrict B K₁ c, shiftOf_restrict B K₂ e,
    shiftOf_restrict B (univ \ K₁) c, shiftOf_restrict B (univ \ K₂) e,
    support_sdiff_image B K₁ c hsep₁, support_sdiff_image B K₂ e hsep₂]
  ring

/-- A tuple separated along a set of coordinates is the same thing as a
pair of tuples, one on each part, with no place in common. -/
theorem tuple_gate_split {Mn : ℕ} (K : Finset (Fin Mn))
    (F : (Fin K.card → B.Place) → (Fin (univ \ K).card → B.Place) → ℝ) :
    (∑ c ∈ (univ : Finset (Fin Mn → B.Place)).filter
        (fun c => ∀ r ∈ K, ∀ r' ∉ K, c r ≠ c r'),
        F (fun r : Fin K.card => c (K.equivFin.symm r).val)
          (fun r : Fin (univ \ K).card => c ((univ \ K).equivFin.symm r).val))
      = ∑ p ∈ (univ : Finset ((Fin K.card → B.Place) ×
            (Fin (univ \ K).card → B.Place))).filter
          (fun p => ∀ r r', p.1 r ≠ p.2 r'), F p.1 p.2 := by
  classical
  refine Finset.sum_nbij'
    (fun c => ((fun r : Fin K.card => c (K.equivFin.symm r).val),
      (fun r : Fin (univ \ K).card => c ((univ \ K).equivFin.symm r).val)))
    (fun p => fun r => if h : r ∈ K then p.1 (K.equivFin ⟨r, h⟩)
      else p.2 ((univ \ K).equivFin ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, h⟩⟩))
    ?_ ?_ ?_ ?_ ?_
  · intro c hc
    have hsep := (Finset.mem_filter.mp hc).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r r' => ?_⟩
    refine hsep (K.equivFin.symm r).val (K.equivFin.symm r).property
      ((univ \ K).equivFin.symm r').val ?_
    have h := ((univ \ K).equivFin.symm r').property
    exact (Finset.mem_sdiff.mp h).2
  · intro p hp
    have hgate := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr r' hr' => ?_⟩
    dsimp only
    rw [dif_pos hr, dif_neg hr']
    exact hgate _ _
  · intro c _
    funext r
    dsimp only
    by_cases h : r ∈ K
    · rw [dif_pos h]
      exact congrArg c (congrArg Subtype.val (K.equivFin.symm_apply_apply ⟨r, h⟩))
    · rw [dif_neg h]
      exact congrArg c (congrArg Subtype.val
        ((univ \ K).equivFin.symm_apply_apply ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, h⟩⟩))
  · intro p _
    refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
    · have h : ((K.equivFin.symm r : {x // x ∈ K}) : Fin Mn) ∈ K :=
        (K.equivFin.symm r).property
      show (if h' : ((K.equivFin.symm r : {x // x ∈ K}) : Fin Mn) ∈ K then
          p.1 (K.equivFin ⟨_, h'⟩) else _) = p.1 r
      rw [dif_pos h]
      refine congrArg p.1 ?_
      have : (⟨((K.equivFin.symm r : {x // x ∈ K}) : Fin Mn), h⟩ : {x // x ∈ K})
          = K.equivFin.symm r := Subtype.ext rfl
      rw [this, Equiv.apply_symm_apply]
    · have h : (((univ \ K).equivFin.symm r : {x // x ∈ univ \ K}) : Fin Mn) ∈ univ \ K :=
        ((univ \ K).equivFin.symm r).property
      have h' : (((univ \ K).equivFin.symm r : {x // x ∈ univ \ K}) : Fin Mn) ∉ K :=
        (Finset.mem_sdiff.mp h).2
      show (if h'' : (((univ \ K).equivFin.symm r : {x // x ∈ univ \ K}) : Fin Mn) ∈ K then
          _ else p.2 ((univ \ K).equivFin ⟨_, _⟩)) = p.2 r
      rw [dif_neg h']
      refine congrArg p.2 ?_
      have : (⟨(((univ \ K).equivFin.symm r : {x // x ∈ univ \ K}) : Fin Mn),
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h'⟩⟩ : {x // x ∈ univ \ K})
          = (univ \ K).equivFin.symm r := Subtype.ext rfl
      rw [this, Equiv.apply_symm_apply]
  · intro c _
    rfl

/-- Swapping a sum with a sum gated by a condition on both indices. -/
theorem sum_filter_comm {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (p : α → β → Prop) [∀ x y, Decidable (p x y)] (f : α → β → ℝ) :
    (∑ x : α, ∑ y ∈ (univ : Finset β).filter (fun y => p x y), f x y)
      = ∑ y : β, ∑ x ∈ (univ : Finset α).filter (fun x => p x y), f x y := by
  classical
  simp only [Finset.sum_filter]
  exact Finset.sum_comm

/-- **The surviving configurations of (21.5), gathered into the four
groups.**  Summing `config_split` over the two tuples and moving the
sums over the divisions of the coordinates outside, each division
contributes the pure products of four tuples, two for each index, gated
so that the two halves of one tuple keep their places apart. -/
theorem config_sum_split {Mn Nn : ℕ} (Φ : ℝ → ℝ → ℝ) :
    (∑ c : Fin Mn → B.Place, ∑ e : Fin Nn → B.Place,
        pureProd B c * pureProd B e *
          (∑ T₁ ∈ (support B c).powerset, ∑ T₂ ∈ (support B e).powerset,
            Φ ((∑ j ∈ T₁, coordLog B.J j.val) + ∑ j ∈ T₂, coordLog B.J j.val)
              ((∑ j ∈ support B c \ T₁, coordLog B.J j.val)
                + ∑ j ∈ support B e \ T₂, coordLog B.J j.val)))
      = ∑ K₁ : Finset (Fin Mn), ∑ K₂ : Finset (Fin Nn),
          ∑ p₁ ∈ (univ : Finset ((Fin K₁.card → B.Place) ×
              (Fin (univ \ K₁).card → B.Place))).filter
                (fun p => ∀ r r', p.1 r ≠ p.2 r'),
            ∑ p₂ ∈ (univ : Finset ((Fin K₂.card → B.Place) ×
                (Fin (univ \ K₂).card → B.Place))).filter
                  (fun p => ∀ r r', p.1 r ≠ p.2 r'),
              (pureProd B p₁.1 * pureProd B p₂.1) * (pureProd B p₁.2 * pureProd B p₂.2) *
                Φ (shiftOf B p₁.1 + shiftOf B p₂.1)
                  (shiftOf B p₁.2 + shiftOf B p₂.2) := by
  classical
  refine Eq.trans (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ =>
    config_split B c e Φ) ?_
  refine Eq.trans (Finset.sum_congr rfl fun c _ => Finset.sum_comm) ?_
  refine Eq.trans (sum_filter_comm _ _) ?_
  refine Eq.trans (Finset.sum_congr rfl fun K₁ _ => Finset.sum_congr rfl fun c _ =>
    sum_filter_comm _ _) ?_
  refine Eq.trans (Finset.sum_congr rfl fun K₁ _ => Finset.sum_comm) ?_
  refine Finset.sum_congr rfl fun K₁ _ => Finset.sum_congr rfl fun K₂ _ => ?_
  refine Eq.trans (tuple_gate_split B K₁ (fun c₁ c₂ =>
    ∑ e ∈ (univ : Finset (Fin Nn → B.Place)).filter
        (fun e => ∀ r ∈ K₂, ∀ r' ∉ K₂, e r ≠ e r'),
      (fun e₁ e₂ => (pureProd B c₁ * pureProd B e₁) * (pureProd B c₂ * pureProd B e₂) *
                Φ (shiftOf B c₁ + shiftOf B e₁) (shiftOf B c₂ + shiftOf B e₂))
        (fun r : Fin K₂.card => e (K₂.equivFin.symm r).val)
        (fun r : Fin (univ \ K₂).card => e ((univ \ K₂).equivFin.symm r).val))) ?_
  exact Finset.sum_congr rfl fun p₁ _ =>
    tuple_gate_split B K₂ (fun e₁ e₂ =>
      (fun c₁ c₂ => (pureProd B c₁ * pureProd B e₁) * (pureProd B c₂ * pureProd B e₂) *
                Φ (shiftOf B c₁ + shiftOf B e₁) (shiftOf B c₂ + shiftOf B e₂)) p₁.1 p₁.2)

/-- The absolute value of a pure product: the signs of `pure_prod_sign`
cancel, leaving the inverse factors and the logarithms. -/
theorem pureProd_abs {n : ℕ} (t : Fin n → B.Place) :
    |pureProd B t|
      = (∏ j ∈ support B t, 1/(B.p j - 1)) * ∏ i, coordLog B.J (t i).val := by
  classical
  have hprod : (∏ j ∈ support B t, coordLog B.J j.val ^ multi t j)
      = ∏ i, coordLog B.J (t i).val := prod_mult_pow B t (fun j => coordLog B.J j.val)
  have hnn : (0:ℝ) ≤ (∏ j ∈ support B t, 1/(B.p j - 1)) *
      ∏ j ∈ support B t, coordLog B.J j.val ^ multi t j := by
    refine mul_nonneg (Finset.prod_nonneg fun j _ => ?_)
      (Finset.prod_nonneg fun j _ => pow_nonneg (coordLog_place_nonneg B j) _)
    have := place_sub_pos B j
    positivity
  rw [pureProd, pure_prod_sign B (multi t) (support B t), abs_mul, abs_pow, abs_neg,
    abs_one, one_pow, one_mul, abs_of_nonneg hnn, hprod]

/-- The absolute pure products, grouped by the support. -/
theorem pure_abs_grouped {n : ℕ} :
    (∑ t : Fin n → B.Place, |pureProd B t|)
      = ∑ S ∈ (univ : Finset B.Place).powerset,
          (∏ j ∈ S, 1/(B.p j - 1)) * surjSum B S n := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
      (t := (univ : Finset B.Place).powerset) (g := fun t : Fin n → B.Place => support B t)
      (fun t _ => Finset.mem_powerset.mpr (Finset.subset_univ _))]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hfib : ∀ t ∈ (univ : Finset (Fin n → B.Place)).filter
      (fun t => support B t = S),
      |pureProd B t| = (∏ j ∈ S, 1/(B.p j - 1)) * ∏ i, coordLog B.J (t i).val := by
    intro t ht
    have hS : support B t = S := (Finset.mem_filter.mp ht).2
    rw [pureProd_abs B t, hS]
  refine (Finset.sum_congr rfl hfib).trans ?_
  rw [← Finset.mul_sum, surjSum]

/-- **The absolute pure products of one order weigh no more than a
constant.**  Each size of the expansion is bounded through
`group_to_nested` with the constant function one: the part with a
repeated place is nonnegative and may be dropped, and each nested sum is
bounded by the total weight of its levels. -/
theorem pure_abs_sum_le {w : ℝ} (hw : 0 ≤ w) (n : ℕ)
    (hlev : ∀ m, m ≤ n → (∑ j : B.Place,
      coordLog B.J j.val ^ (m+1) / (B.p j - 1)) ≤ w) :
    (∑ t : Fin n → B.Place, |pureProd B t|)
      ≤ ∑ s ∈ Finset.range (n+1), (1/(s.factorial:ℝ)) *
          ((∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), (Nat.multinomial (univ : Finset (Fin s)) c : ℝ)) * w^s) := by
  classical
  rw [pure_abs_grouped B,
    powerset_to_sizes B n (fun S => (∏ j ∈ S, 1/(B.p j - 1)) * surjSum B S n)
      (fun S hS => by
        show (∏ j ∈ S, 1/(B.p j - 1)) * surjSum B S n = 0
        rw [surjSum_multinomial, multiTerm_eq_zero_of_card_lt B S hS, mul_zero])]
  refine Finset.sum_le_sum fun s _ => ?_
  have hfac : (0:ℝ) < (s.factorial : ℝ) := by exact_mod_cast s.factorial_pos
  have hcr : ∀ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), ∀ r : Fin s, c r ≤ n ∧ c r ≠ 0 := by
    intro c hc r
    have h2 := (Finset.mem_filter.mp hc).2
    have h1 := (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hc).1).1
    refine ⟨?_, h2 r⟩
    calc c r ≤ ∑ i : Fin s, c i :=
          Finset.single_le_sum (f := c) (fun i _ => Nat.zero_le _) (mem_univ r)
      _ = n := h1
  have hmain : (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
        nestedPrime B (List.ofFn (fun r => c r - 1)) (fun _ => (1:ℝ)) 0)
      ≤ (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), (Nat.multinomial (univ : Finset (Fin s)) c : ℝ)) * w^s := by
    refine (Finset.sum_le_sum ?_).trans_eq (Finset.sum_mul _ _ _).symm
    intro c hc
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hcs : ∀ m ∈ List.ofFn (fun r : Fin s => c r - 1),
        (∑ j : B.Place, coordLog B.J j.val ^ (m+1) / (B.p j - 1)) ≤ w := by
      intro m hmem
      obtain ⟨r, hr⟩ := List.mem_ofFn.mp hmem
      obtain ⟨hle, _⟩ := hcr c hc r
      have hr' : c r - 1 = m := hr
      exact hlev m (by omega)
    have h := nestedPrime_abs_le_nonneg B (F := fun _ => (1:ℝ)) (M := 1) (w := w)
      (fun _ _ => by simp) hw (List.ofFn (fun r : Fin s => c r - 1)) hcs 0 le_rfl
    rw [List.length_ofFn, mul_one] at h
    exact le_trans (le_abs_self _) h
  have hnon : (0:ℝ) ≤ ∑ t ∈ (univ : Finset (Fin s → B.Place)).filter
      (fun t => ¬ Function.Injective t),
      (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
        ((∏ r, coordLog B.J (t r).val ^ c r / (B.p (t r) - 1)) *
          (fun _ : ℝ => (1:ℝ)) (∑ r, coordLog B.J (t r).val))) := by
    refine Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun c _ => ?_
    refine mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Finset.prod_nonneg fun r _ => ?_) (by norm_num))
    exact div_nonneg (pow_nonneg (coordLog_place_nonneg B (t r)) _) (place_sub_pos B (t r)).le
  have hgn := group_to_nested B (fun _ => (1:ℝ)) s n
  have hrw : (∑ S ∈ Finset.powersetCard s (univ : Finset B.Place),
        (∏ j ∈ S, 1/(B.p j - 1)) * surjSum B S n)
      = ∑ S ∈ Finset.powersetCard s (univ : Finset B.Place),
        ((∏ j ∈ S, 1/(B.p j - 1)) * multiTerm B S n *
          (fun _ : ℝ => (1:ℝ)) (∑ j ∈ S, coordLog B.J j.val)) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [surjSum_multinomial]
    norm_num
  rw [show (1/(s.factorial:ℝ)) * ((∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), (Nat.multinomial (univ : Finset (Fin s)) c : ℝ)) * w^s)
      = ((∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), (Nat.multinomial (univ : Finset (Fin s)) c : ℝ)) * w^s)/(s.factorial:ℝ) from by ring,
    le_div_iff₀ hfac, mul_comm, hrw, hgn]
  linarith

/-- The coordinates of a tuple that land on a given place, cut away: a
tuple whose fibre over `j` is `R` is a tuple on the other coordinates
that avoids `j`. -/
theorem tuple_fiber_split {n : ℕ} (j : B.Place) (R : Finset (Fin n))
    (F : (Fin (univ \ R).card → B.Place) → ℝ) :
    (∑ c ∈ (univ : Finset (Fin n → B.Place)).filter
        (fun c => (univ : Finset (Fin n)).filter (fun r => c r = j) = R),
        F (fun r : Fin (univ \ R).card => c ((univ \ R).equivFin.symm r).val))
      = ∑ c' ∈ (univ : Finset (Fin (univ \ R).card → B.Place)).filter
          (fun c' => ∀ r, c' r ≠ j), F c' := by
  classical
  refine Finset.sum_nbij'
    (fun c => (fun r : Fin (univ \ R).card => c ((univ \ R).equivFin.symm r).val))
    (fun c' => fun r => if h : r ∈ R then j
      else c' ((univ \ R).equivFin ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, h⟩⟩))
    ?_ ?_ ?_ ?_ ?_
  · intro c hc
    have hfib := (Finset.mem_filter.mp hc).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩
    intro hcj
    have hmem : (((univ \ R).equivFin.symm r : {x // x ∈ univ \ R}) : Fin n)
        ∈ (univ : Finset (Fin n)).filter (fun r => c r = j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj⟩
    rw [hfib] at hmem
    exact (Finset.mem_sdiff.mp ((univ \ R).equivFin.symm r).property).2 hmem
  · intro c' hc'
    have hne := (Finset.mem_filter.mp hc').2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hr
      by_cases h : r ∈ R
      · exact h
      · rw [dif_neg h] at hr
        exact absurd hr (hne _)
    · intro hr
      rw [dif_pos hr]
  · intro c hc
    have hfib := (Finset.mem_filter.mp hc).2
    funext r
    dsimp only
    by_cases h : r ∈ R
    · have : c r = j := by
        have : r ∈ (univ : Finset (Fin n)).filter (fun r => c r = j) := by rw [hfib]; exact h
        exact (Finset.mem_filter.mp this).2
      rw [dif_pos h, this]
    · rw [dif_neg h]
      exact congrArg c (congrArg Subtype.val
        ((univ \ R).equivFin.symm_apply_apply ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, h⟩⟩))
  · intro c' _
    funext r
    have h : ((((univ \ R).equivFin.symm r) : {x // x ∈ univ \ R}) : Fin n) ∉ R :=
      (Finset.mem_sdiff.mp ((univ \ R).equivFin.symm r).property).2
    show (if h'' : ((((univ \ R).equivFin.symm r) : {x // x ∈ univ \ R}) : Fin n) ∈ R then j
        else c' ((univ \ R).equivFin ⟨_, _⟩)) = c' r
    rw [dif_neg h]
    refine congrArg c' ?_
    have : (⟨((((univ \ R).equivFin.symm r) : {x // x ∈ univ \ R}) : Fin n),
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ : {x // x ∈ univ \ R})
        = (univ \ R).equivFin.symm r := Subtype.ext rfl
    rw [this, Equiv.apply_symm_apply]
  · intro c _
    rfl

/-- The places the coordinates of one fibre occupy: just the one. -/
theorem image_fiber_eq {n : ℕ} (j : B.Place) (c : Fin n → B.Place) {R : Finset (Fin n)}
    (hfib : (univ : Finset (Fin n)).filter (fun r => c r = j) = R) (hR : R.Nonempty) :
    Finset.image c R = {j} := by
  classical
  ext x
  simp only [Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨r, hr, rfl⟩
    have h : r ∈ (univ : Finset (Fin n)).filter (fun r => c r = j) := by
      rw [hfib]; exact hr
    exact (Finset.mem_filter.mp h).2
  · intro hx
    obtain ⟨r, hr⟩ := hR
    have h : r ∈ (univ : Finset (Fin n)).filter (fun r => c r = j) := by
      rw [hfib]; exact hr
    refine ⟨r, hr, ?_⟩
    rw [(Finset.mem_filter.mp h).2]
    exact hx.symm

/-- The other coordinates avoid the place of the fibre. -/
theorem fiber_compl_ne {n : ℕ} (j : B.Place) (c : Fin n → B.Place) {R : Finset (Fin n)}
    (hfib : (univ : Finset (Fin n)).filter (fun r => c r = j) = R) :
    j ∉ Finset.image c (univ \ R) := by
  classical
  intro hj
  obtain ⟨r, hr, hrj⟩ := Finset.mem_image.mp hj
  have h : r ∈ (univ : Finset (Fin n)).filter (fun r => c r = j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrj⟩
  rw [hfib] at h
  exact (Finset.mem_sdiff.mp hr).2 h

/-- A product over the coordinates splits at the fibre over one place. -/
theorem prod_coords_fiber {n : ℕ} (j : B.Place) (c : Fin n → B.Place) {R : Finset (Fin n)}
    (hfib : (univ : Finset (Fin n)).filter (fun r => c r = j) = R) (f : B.Place → ℝ) :
    (∏ i, f (c i))
      = f j ^ R.card * ∏ i : Fin (univ \ R).card, f (c ((univ \ R).equivFin.symm i).val) := by
  classical
  have h1 : (∏ i, f (c i)) = (∏ r ∈ R, f (c r)) * ∏ r ∈ univ \ R, f (c r) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ R)]
  have h2 : (∏ r ∈ R, f (c r)) = f j ^ R.card := by
    have hc : ∀ r ∈ R, f (c r) = f j := by
      intro r hr
      have h : r ∈ (univ : Finset (Fin n)).filter (fun r => c r = j) := by
        rw [hfib]; exact hr
      rw [(Finset.mem_filter.mp h).2]
    rw [Finset.prod_congr rfl hc, Finset.prod_const]
  have h3 : (∏ r ∈ univ \ R, f (c r))
      = ∏ i : Fin (univ \ R).card, f (c ((univ \ R).equivFin.symm i).val) := by
    rw [← Finset.prod_coe_sort (univ \ R) (fun r => f (c r))]
    exact Fintype.prod_equiv (univ \ R).equivFin _ _
      (fun x => by rw [Equiv.symm_apply_apply])
  rw [h1, h2, h3]

/-- The pure product of a tuple splits at the fibre over one place: the
place takes one inverse factor and a power of its logarithm, and the
other coordinates form a tuple that avoids it. -/
theorem pureProd_fiber {n : ℕ} (j : B.Place) (c : Fin n → B.Place) {R : Finset (Fin n)}
    (hfib : (univ : Finset (Fin n)).filter (fun r => c r = j) = R) (hR : R.Nonempty) :
    |pureProd B c|
      = (coordLog B.J j.val ^ R.card / (B.p j - 1)) *
        |pureProd B (fun r : Fin (univ \ R).card => c ((univ \ R).equivFin.symm r).val)| := by
  classical
  have hout : j ∉ Finset.image c (univ \ R) := fiber_compl_ne B j c hfib
  rw [pureProd_abs, pureProd_abs, support_restrict B (univ \ R) c (univ \ R).equivFin,
    support_union_split B R c, image_fiber_eq B j c hfib hR,
    Finset.prod_union (Finset.disjoint_singleton_left.mpr hout), Finset.prod_singleton,
    prod_coords_fiber B j c hfib (fun x => coordLog B.J x.val)]
  ring

/-- The bound of `pure_abs_sum_le`, named for reuse. -/
def absWeightBound (w : ℝ) (m : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (m+1), (1/(s.factorial:ℝ)) *
    ((∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) m).filter (fun c => ∀ r, c r ≠ 0),
      (Nat.multinomial (univ : Finset (Fin s)) c : ℝ)) * w^s)

theorem absWeightBound_nonneg {w : ℝ} (hw : 0 ≤ w) (m : ℕ) : 0 ≤ absWeightBound w m := by
  refine Finset.sum_nonneg fun s _ => mul_nonneg (by positivity) (mul_nonneg ?_ (by positivity))
  exact Finset.sum_nonneg fun c _ => Nat.cast_nonneg _

/-- `pure_abs_sum_le` with its bound named. -/
theorem pure_abs_sum_le' {w : ℝ} (hw : 0 ≤ w) (m : ℕ)
    (hlev : ∀ i, i ≤ m → (∑ j : B.Place,
      coordLog B.J j.val ^ (i+1) / (B.p j - 1)) ≤ w) :
    (∑ t : Fin m → B.Place, |pureProd B t|) ≤ absWeightBound w m :=
  pure_abs_sum_le B hw m hlev

/-- The constant of `place_weight_le`. -/
def placeWeightConst (a w : ℝ) (n : ℕ) : ℝ :=
  ∑ R ∈ (univ : Finset (Finset (Fin n))).filter (fun R => R.Nonempty),
    a^(R.card - 1) * absWeightBound w (univ \ R).card

theorem placeWeightConst_nonneg {a w : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w) (n : ℕ) :
    0 ≤ placeWeightConst a w n :=
  Finset.sum_nonneg fun R _ => mul_nonneg (pow_nonneg ha _) (absWeightBound_nonneg hw _)

/-- **The tuples that meet one place weigh no more than its own inverse
factor.**  Cutting away the coordinates that land on the place leaves a
tuple avoiding it, whose weight is bounded by `pure_abs_sum_le`, while
the place itself contributes one inverse factor and one logarithm; the
higher powers of the logarithm are absorbed into the constant. -/
theorem place_weight_le {w : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ a) (n : ℕ)
    (hlev : ∀ m, m ≤ n → (∑ j : B.Place,
      coordLog B.J j.val ^ (m+1) / (B.p j - 1)) ≤ w)
    (hla : ∀ j : B.Place, coordLog B.J j.val ≤ a) (j : B.Place) :
    (∑ c ∈ (univ : Finset (Fin n → B.Place)).filter (fun c => j ∈ support B c),
        |pureProd B c|)
      ≤ (coordLog B.J j.val / (B.p j - 1)) * placeWeightConst a w n := by
  classical
  have hpj : (0:ℝ) < B.p j - 1 := place_sub_pos B j
  have hlj : (0:ℝ) ≤ coordLog B.J j.val := coordLog_place_nonneg B j
  have hfibsum : (∑ c ∈ (univ : Finset (Fin n → B.Place)).filter
        (fun c => j ∈ support B c), |pureProd B c|)
      = ∑ R ∈ (univ : Finset (Finset (Fin n))).filter (fun R => R.Nonempty),
          ∑ c ∈ ((univ : Finset (Fin n → B.Place)).filter
            (fun c => j ∈ support B c)).filter
            (fun c => (univ : Finset (Fin n)).filter (fun r => c r = j) = R),
            |pureProd B c| := by
    refine (Finset.sum_fiberwise_of_maps_to ?_ _).symm
    intro c hc
    obtain ⟨r, hr⟩ := exists_of_mem_support B c (Finset.mem_filter.mp hc).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩⟩
  rw [hfibsum, placeWeightConst, Finset.mul_sum]
  refine Finset.sum_le_sum fun R hR => ?_
  have hRne : R.Nonempty := (Finset.mem_filter.mp hR).2
  have hRpos : 0 < R.card := Finset.card_pos.mpr hRne
  have hcard : (univ \ R).card ≤ n := by
    have h := Finset.card_le_card (Finset.subset_univ (univ \ R))
    simpa using h
  have hset : ((univ : Finset (Fin n → B.Place)).filter (fun c => j ∈ support B c)).filter
      (fun c => (univ : Finset (Fin n)).filter (fun r => c r = j) = R)
      = (univ : Finset (Fin n → B.Place)).filter
        (fun c => (univ : Finset (Fin n)).filter (fun r => c r = j) = R) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, h⟩
      exact h
    · intro h
      refine ⟨?_, h⟩
      obtain ⟨r, hr⟩ := hRne
      have hr' : r ∈ (univ : Finset (Fin n)).filter (fun r => c r = j) := by
        rw [h]; exact hr
      have hcr : c r = j := (Finset.mem_filter.mp hr').2
      rw [← hcr]
      exact mem_support_self B c r
  have hterm : ∀ c ∈ (univ : Finset (Fin n → B.Place)).filter
      (fun c => (univ : Finset (Fin n)).filter (fun r => c r = j) = R),
      |pureProd B c| = (coordLog B.J j.val ^ R.card / (B.p j - 1)) *
        |pureProd B (fun r : Fin (univ \ R).card =>
          c ((univ \ R).equivFin.symm r).val)| :=
    fun c hc => pureProd_fiber B j c (Finset.mem_filter.mp hc).2 hRne
  rw [hset, Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    tuple_fiber_split B j R (fun c' => |pureProd B c'|)]
  have hC : (0:ℝ) ≤ absWeightBound w (univ \ R).card := absWeightBound_nonneg hw _
  have hrest : (∑ c' ∈ (univ : Finset (Fin (univ \ R).card → B.Place)).filter
      (fun c' => ∀ r, c' r ≠ j), |pureProd B c'|)
      ≤ absWeightBound w (univ \ R).card := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun c' _ _ => abs_nonneg _)) ?_
    exact pure_abs_sum_le' B hw _ (fun i hi => hlev i (hi.trans hcard))
  have hpow : coordLog B.J j.val ^ R.card
      ≤ coordLog B.J j.val * a ^ (R.card - 1) := by
    obtain ⟨m, hm⟩ : ∃ m, R.card = m + 1 := ⟨R.card - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, pow_succ]
    calc coordLog B.J j.val ^ m * coordLog B.J j.val
        ≤ a ^ m * coordLog B.J j.val :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left hlj (hla j) m) hlj
      _ = coordLog B.J j.val * a ^ m := by ring
  have h1 : coordLog B.J j.val ^ R.card * absWeightBound w (univ \ R).card
      ≤ coordLog B.J j.val * a ^ (R.card - 1) * absWeightBound w (univ \ R).card :=
    mul_le_mul_of_nonneg_right hpow hC
  have hinv : (0:ℝ) ≤ 1/(B.p j - 1) := by positivity
  calc coordLog B.J j.val ^ R.card / (B.p j - 1) *
        (∑ c' ∈ (univ : Finset (Fin (univ \ R).card → B.Place)).filter
          (fun c' => ∀ r, c' r ≠ j), |pureProd B c'|)
      ≤ coordLog B.J j.val ^ R.card / (B.p j - 1) *
          absWeightBound w (univ \ R).card := by
        refine mul_le_mul_of_nonneg_left hrest ?_
        positivity
    _ = (1/(B.p j - 1)) * (coordLog B.J j.val ^ R.card *
          absWeightBound w (univ \ R).card) := by ring
    _ ≤ (1/(B.p j - 1)) * (coordLog B.J j.val * a ^ (R.card - 1) *
          absWeightBound w (univ \ R).card) := mul_le_mul_of_nonneg_left h1 hinv
    _ = coordLog B.J j.val / (B.p j - 1) *
          (a ^ (R.card - 1) * absWeightBound w (univ \ R).card) := by ring

/-- **Pairs of tuples that share a place weigh what the shared place
weighs twice.**  Each such pair is counted at one of its shared places,
where `place_weight_le` gives each half one inverse factor and one
logarithm of that place; what is left is the square of the share. -/
theorem share_pair_le {w : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ a) (m₁ m₂ : ℕ)
    (hlev : ∀ m, m ≤ max m₁ m₂ → (∑ j : B.Place,
      coordLog B.J j.val ^ (m+1) / (B.p j - 1)) ≤ w)
    (hla : ∀ j : B.Place, coordLog B.J j.val ≤ a) :
    (∑ c₁ : Fin m₁ → B.Place, ∑ c₂ ∈ (univ : Finset (Fin m₂ → B.Place)).filter
        (fun c₂ => ¬ Disjoint (support B c₁) (support B c₂)),
        |pureProd B c₁| * |pureProd B c₂|)
      ≤ (∑ j : B.Place, (coordLog B.J j.val / (B.p j - 1))^2) *
        (placeWeightConst a w m₁ * placeWeightConst a w m₂) := by
  classical
  have hstep : ∀ c₁ : Fin m₁ → B.Place,
      (∑ c₂ ∈ (univ : Finset (Fin m₂ → B.Place)).filter
        (fun c₂ => ¬ Disjoint (support B c₁) (support B c₂)),
        |pureProd B c₁| * |pureProd B c₂|)
      ≤ ∑ c₂ : Fin m₂ → B.Place, ∑ j : B.Place,
          (if j ∈ support B c₁ ∧ j ∈ support B c₂ then
            |pureProd B c₁| * |pureProd B c₂| else 0) := by
    intro c₁
    refine le_trans (Finset.sum_le_sum (fun c₂ hc₂ => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun c₂ _ _ => Finset.sum_nonneg fun j _ => by positivity))
    have hnd := (Finset.mem_filter.mp hc₂).2
    obtain ⟨j₀, hj₀⟩ := Finset.not_disjoint_iff.mp hnd
    rw [← Finset.sum_filter]
    exact Finset.single_le_sum (f := fun _ : B.Place => |pureProd B c₁| * |pureProd B c₂|)
      (fun _ _ => by positivity)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩)
  refine le_trans (Finset.sum_le_sum fun c₁ _ => hstep c₁) ?_
  have hswap : (∑ c₁ : Fin m₁ → B.Place, ∑ c₂ : Fin m₂ → B.Place, ∑ j : B.Place,
        (if j ∈ support B c₁ ∧ j ∈ support B c₂ then
          |pureProd B c₁| * |pureProd B c₂| else 0))
      = ∑ j : B.Place,
          (∑ c₁ ∈ (univ : Finset (Fin m₁ → B.Place)).filter
            (fun c₁ => j ∈ support B c₁), |pureProd B c₁|) *
          (∑ c₂ ∈ (univ : Finset (Fin m₂ → B.Place)).filter
            (fun c₂ => j ∈ support B c₂), |pureProd B c₂|) := by
    have step1 : (∑ c₁ : Fin m₁ → B.Place, ∑ c₂ : Fin m₂ → B.Place, ∑ j : B.Place,
          (if j ∈ support B c₁ ∧ j ∈ support B c₂ then
            |pureProd B c₁| * |pureProd B c₂| else 0))
        = ∑ c₁ : Fin m₁ → B.Place, ∑ j : B.Place, ∑ c₂ : Fin m₂ → B.Place,
          (if j ∈ support B c₁ ∧ j ∈ support B c₂ then
            |pureProd B c₁| * |pureProd B c₂| else 0) :=
      Finset.sum_congr rfl fun c₁ _ => Finset.sum_comm
    refine step1.trans (Finset.sum_comm.trans ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
    by_cases h1 : j ∈ support B c₁ <;> by_cases h2 : j ∈ support B c₂ <;>
      simp [h1, h2]
  rw [hswap, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := place_weight_le B hw ha m₁
    (fun m hmn => hlev m (hmn.trans (le_max_left _ _))) hla j
  have h2 := place_weight_le B hw ha m₂
    (fun m hmn => hlev m (hmn.trans (le_max_right _ _))) hla j
  have hn1 : (0:ℝ) ≤ ∑ c₁ ∈ (univ : Finset (Fin m₁ → B.Place)).filter
      (fun c₁ => j ∈ support B c₁), |pureProd B c₁| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hn2 : (0:ℝ) ≤ ∑ c₂ ∈ (univ : Finset (Fin m₂ → B.Place)).filter
      (fun c₂ => j ∈ support B c₂), |pureProd B c₂| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hK1 : (0:ℝ) ≤ placeWeightConst a w m₁ := placeWeightConst_nonneg ha hw m₁
  have hK2 : (0:ℝ) ≤ placeWeightConst a w m₂ := placeWeightConst_nonneg ha hw m₂
  have hdj : (0:ℝ) ≤ coordLog B.J j.val / (B.p j - 1) :=
    div_nonneg (coordLog_place_nonneg B j) (place_sub_pos B j).le
  calc (∑ c₁ ∈ (univ : Finset (Fin m₁ → B.Place)).filter
        (fun c₁ => j ∈ support B c₁), |pureProd B c₁|) *
        (∑ c₂ ∈ (univ : Finset (Fin m₂ → B.Place)).filter
          (fun c₂ => j ∈ support B c₂), |pureProd B c₂|)
      ≤ (coordLog B.J j.val / (B.p j - 1) * placeWeightConst a w m₁) *
        (coordLog B.J j.val / (B.p j - 1) * placeWeightConst a w m₂) :=
        mul_le_mul h1 h2 hn2 (mul_nonneg hdj hK1)
    _ = (coordLog B.J j.val / (B.p j - 1))^2 *
        (placeWeightConst a w m₁ * placeWeightConst a w m₂) := by ring

/-- The gated double sum of `config_sum_split`, over pairs of tuples,
written as a four-fold sum with the gate as a condition. -/
theorem gate_pair_to_four {m₁ m₂ n₁ n₂ : ℕ} (F : (Fin m₁ → B.Place) → (Fin m₂ → B.Place) →
    (Fin n₁ → B.Place) → (Fin n₂ → B.Place) → ℝ) :
    (∑ p₁ ∈ (univ : Finset ((Fin m₁ → B.Place) × (Fin m₂ → B.Place))).filter
        (fun p => ∀ r r', p.1 r ≠ p.2 r'),
      ∑ p₂ ∈ (univ : Finset ((Fin n₁ → B.Place) × (Fin n₂ → B.Place))).filter
        (fun p => ∀ r r', p.1 r ≠ p.2 r'),
        F p₁.1 p₁.2 p₂.1 p₂.2)
      = ∑ A : Fin m₁ → B.Place, ∑ A' : Fin m₂ → B.Place,
          ∑ D : Fin n₁ → B.Place, ∑ D' : Fin n₂ → B.Place,
          (if (∀ r r', A r ≠ A' r') ∧ (∀ r r', D r ≠ D' r') then F A A' D D' else 0) := by
  classical
  simp only [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun A' _ => ?_
  by_cases h1 : ∀ r r', A r ≠ A' r'
  · simp only [if_pos h1]
    refine Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun D' _ => ?_
    by_cases h2 : ∀ r r', D r ≠ D' r'
    · rw [if_pos h2, if_pos ⟨h1, h2⟩]
    · rw [if_neg h2, if_neg (fun h => h2 h.2)]
  · simp only [if_neg h1]
    refine (Finset.sum_eq_zero fun D _ => Finset.sum_eq_zero fun D' _ => ?_).symm
    exact if_neg (fun h => h1 h.1)

/-- The free double sum of `side_prod_eval`, over the two indices,
written as the same four-fold sum: the four tuples are grouped by index
there and by tuple here. -/
theorem side_pair_to_four {m₁ m₂ n₁ n₂ : ℕ} (F : (Fin m₁ → B.Place) → (Fin m₂ → B.Place) →
    (Fin n₁ → B.Place) → (Fin n₂ → B.Place) → ℝ) :
    (∑ q₁ : (Fin m₁ → B.Place) × (Fin n₁ → B.Place),
      ∑ q₂ : (Fin m₂ → B.Place) × (Fin n₂ → B.Place),
        F q₁.1 q₂.1 q₁.2 q₂.2)
      = ∑ A : Fin m₁ → B.Place, ∑ A' : Fin m₂ → B.Place,
          ∑ D : Fin n₁ → B.Place, ∑ D' : Fin n₂ → B.Place, F A A' D D' := by
  classical
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_comm]

/-- The gate of `config_sum_split` says exactly that the two halves of a
tuple occupy disjoint sets of places. -/
theorem gate_iff_disjoint {m₁ m₂ : ℕ} (A : Fin m₁ → B.Place) (A' : Fin m₂ → B.Place) :
    (∀ r r', A r ≠ A' r') ↔ Disjoint (support B A) (support B A') := by
  classical
  constructor
  · intro h
    refine Finset.disjoint_left.mpr fun j hj hj' => ?_
    obtain ⟨r, hr⟩ := exists_of_mem_support B A hj
    obtain ⟨r', hr'⟩ := exists_of_mem_support B A' hj'
    exact h r r' (hr.trans hr'.symm)
  · intro h r r' hrr'
    refine Finset.disjoint_left.mp h (mem_support_self B A r) ?_
    rw [hrr']
    exact mem_support_self B A' r'

/-- A gated double sum times a free double sum factors. -/
theorem sum_pair_factor {α β γ ι : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]
    (C : ℝ) (u : α → β → ℝ) (v : γ → ι → ℝ) (p : α → β → Prop)
    [∀ x y, Decidable (p x y)] :
    (∑ x : α, ∑ y : β, ∑ z : γ, ∑ t : ι, (if p x y then C * (u x y * v z t) else 0))
      = C * ((∑ x : α, ∑ y ∈ (univ : Finset β).filter (fun y => p x y), u x y) *
        (∑ z : γ, ∑ t : ι, v z t)) := by
  classical
  have hV : ∀ x : α, ∀ y : β,
      (∑ z : γ, ∑ t : ι, (if p x y then C * (u x y * v z t) else 0))
      = (if p x y then C * u x y else 0) * (∑ z : γ, ∑ t : ι, v z t) := by
    intro x y
    by_cases h : p x y
    · simp only [if_pos h]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    · rw [if_neg h, zero_mul]
      exact Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun t _ => if_neg h
  have hC : (∑ x : α, ∑ y : β, (if p x y then C * u x y else 0))
      = C * ∑ x : α, ∑ y ∈ (univ : Finset β).filter (fun y => p x y), u x y := by
    simp only [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases h : p x y
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, mul_zero]
  calc (∑ x : α, ∑ y : β, ∑ z : γ, ∑ t : ι, (if p x y then C * (u x y * v z t) else 0))
      = ∑ x : α, ∑ y : β, ((if p x y then C * u x y else 0) *
          (∑ z : γ, ∑ t : ι, v z t)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hV x y
    _ = (∑ x : α, ∑ y : β, (if p x y then C * u x y else 0)) *
        (∑ z : γ, ∑ t : ι, v z t) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
    _ = C * ((∑ x : α, ∑ y ∈ (univ : Finset β).filter (fun y => p x y), u x y) *
        (∑ z : γ, ∑ t : ι, v z t)) := by rw [hC]; ring

/-- A free double sum times a gated double sum factors. -/
theorem sum_pair_factor' {α β γ ι : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]
    (C : ℝ) (u : α → β → ℝ) (v : γ → ι → ℝ) (q : γ → ι → Prop)
    [∀ z t, Decidable (q z t)] :
    (∑ x : α, ∑ y : β, ∑ z : γ, ∑ t : ι, (if q z t then C * (u x y * v z t) else 0))
      = C * ((∑ x : α, ∑ y : β, u x y) *
        (∑ z : γ, ∑ t ∈ (univ : Finset ι).filter (fun t => q z t), v z t)) := by
  classical
  have hV : ∀ x : α, ∀ y : β,
      (∑ z : γ, ∑ t : ι, (if q z t then C * (u x y * v z t) else 0))
      = C * u x y * (∑ z : γ, ∑ t ∈ (univ : Finset ι).filter (fun t => q z t), v z t) := by
    intro x y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : q z t
    · rw [if_pos h, if_pos h]
      ring
    · rw [if_neg h, if_neg h, mul_zero]
  have hC2 : (∑ x : α, ∑ y : β, C * u x y) = C * ∑ x : α, ∑ y : β, u x y := by
    simp only [Finset.mul_sum]
  calc (∑ x : α, ∑ y : β, ∑ z : γ, ∑ t : ι, (if q z t then C * (u x y * v z t) else 0))
      = ∑ x : α, ∑ y : β, (C * u x y *
          (∑ z : γ, ∑ t ∈ (univ : Finset ι).filter (fun t => q z t), v z t)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hV x y
    _ = (∑ x : α, ∑ y : β, C * u x y) *
        (∑ z : γ, ∑ t ∈ (univ : Finset ι).filter (fun t => q z t), v z t) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
    _ = C * ((∑ x : α, ∑ y : β, u x y) *
        (∑ z : γ, ∑ t ∈ (univ : Finset ι).filter (fun t => q z t), v z t)) := by
        rw [hC2]; ring

/-- **Dropping the gate costs no more than the weight of the pairs that
share a place.**  The gated sum and the free sum differ by the
configurations where one of the two tuples meets its partner, and there
the other pair contributes no more than its whole weight. -/
theorem gate_four_le {C : ℝ} (hC : 0 ≤ C) (Φ : ℝ → ℝ → ℝ) (m₁ m₂ n₁ n₂ : ℕ)
    (hΦ : ∀ (A : Fin m₁ → B.Place) (A' : Fin m₂ → B.Place) (D : Fin n₁ → B.Place)
      (D' : Fin n₂ → B.Place),
      |Φ (shiftOf B A + shiftOf B D) (shiftOf B A' + shiftOf B D')| ≤ C) :
    |(∑ A : Fin m₁ → B.Place, ∑ A' : Fin m₂ → B.Place,
        ∑ D : Fin n₁ → B.Place, ∑ D' : Fin n₂ → B.Place,
        (if (∀ r r', A r ≠ A' r') ∧ (∀ r r', D r ≠ D' r') then
          (pureProd B A * pureProd B D) * (pureProd B A' * pureProd B D') *
            Φ (shiftOf B A + shiftOf B D) (shiftOf B A' + shiftOf B D') else 0))
      - (∑ A : Fin m₁ → B.Place, ∑ A' : Fin m₂ → B.Place,
          ∑ D : Fin n₁ → B.Place, ∑ D' : Fin n₂ → B.Place,
          (pureProd B A * pureProd B D) * (pureProd B A' * pureProd B D') *
            Φ (shiftOf B A + shiftOf B D) (shiftOf B A' + shiftOf B D'))|
      ≤ C * ((∑ A : Fin m₁ → B.Place, ∑ A' ∈ (univ : Finset (Fin m₂ → B.Place)).filter
            (fun A' => ¬ Disjoint (support B A) (support B A')),
            |pureProd B A| * |pureProd B A'|) *
          (∑ D : Fin n₁ → B.Place, ∑ D' : Fin n₂ → B.Place,
            |pureProd B D| * |pureProd B D'|)
        + (∑ A : Fin m₁ → B.Place, ∑ A' : Fin m₂ → B.Place,
            |pureProd B A| * |pureProd B A'|) *
          (∑ D : Fin n₁ → B.Place, ∑ D' ∈ (univ : Finset (Fin n₂ → B.Place)).filter
            (fun D' => ¬ Disjoint (support B D) (support B D')),
            |pureProd B D| * |pureProd B D'|)) := by
  classical
  set S : (Fin m₁ → B.Place) → (Fin m₂ → B.Place) → (Fin n₁ → B.Place) →
      (Fin n₂ → B.Place) → ℝ :=
    fun A A' D D' => (pureProd B A * pureProd B D) * (pureProd B A' * pureProd B D') *
      Φ (shiftOf B A + shiftOf B D) (shiftOf B A' + shiftOf B D') with hS
  have hsub : (∑ A : Fin m₁ → B.Place, ∑ A' : Fin m₂ → B.Place,
      ∑ D : Fin n₁ → B.Place, ∑ D' : Fin n₂ → B.Place,
      ((if (∀ r r', A r ≠ A' r') ∧ (∀ r r', D r ≠ D' r') then S A A' D D' else 0)
        - S A A' D D'))
      = (∑ A : Fin m₁ → B.Place, ∑ A' : Fin m₂ → B.Place,
          ∑ D : Fin n₁ → B.Place, ∑ D' : Fin n₂ → B.Place,
          (if (∀ r r', A r ≠ A' r') ∧ (∀ r r', D r ≠ D' r') then S A A' D D' else 0))
        - (∑ A : Fin m₁ → B.Place, ∑ A' : Fin m₂ → B.Place,
            ∑ D : Fin n₁ → B.Place, ∑ D' : Fin n₂ → B.Place, S A A' D D') := by
    simp only [Finset.sum_sub_distrib]
  have habs : |(∑ A : Fin m₁ → B.Place, ∑ A' : Fin m₂ → B.Place,
        ∑ D : Fin n₁ → B.Place, ∑ D' : Fin n₂ → B.Place,
        (if (∀ r r', A r ≠ A' r') ∧ (∀ r r', D r ≠ D' r') then S A A' D D' else 0))
      - (∑ A : Fin m₁ → B.Place, ∑ A' : Fin m₂ → B.Place,
          ∑ D : Fin n₁ → B.Place, ∑ D' : Fin n₂ → B.Place, S A A' D D')|
      ≤ ∑ A : Fin m₁ → B.Place, ∑ A' : Fin m₂ → B.Place,
        ∑ D : Fin n₁ → B.Place, ∑ D' : Fin n₂ → B.Place,
        ((if ¬ Disjoint (support B A) (support B A') then
            C * (|pureProd B A| * |pureProd B A'| * (|pureProd B D| * |pureProd B D'|)) else 0)
          + (if ¬ Disjoint (support B D) (support B D') then
            C * (|pureProd B A| * |pureProd B A'| * (|pureProd B D| * |pureProd B D'|))
              else 0)) := by
    rw [← hsub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A' _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun D _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun D' _ => ?_)
    have hSbound : |S A A' D D'|
        ≤ C * (|pureProd B A| * |pureProd B A'| * (|pureProd B D| * |pureProd B D'|)) := by
      rw [hS]
      simp only [abs_mul]
      have h1 : |Φ (shiftOf B A + shiftOf B D) (shiftOf B A' + shiftOf B D')| ≤ C :=
        hΦ A A' D D'
      calc |pureProd B A| * |pureProd B D| * (|pureProd B A'| * |pureProd B D'|) *
            |Φ (shiftOf B A + shiftOf B D) (shiftOf B A' + shiftOf B D')|
          ≤ |pureProd B A| * |pureProd B D| * (|pureProd B A'| * |pureProd B D'|) * C :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C * (|pureProd B A| * |pureProd B A'| * (|pureProd B D| * |pureProd B D'|)) := by
            ring
    by_cases hg : (∀ r r', A r ≠ A' r') ∧ (∀ r r', D r ≠ D' r')
    · rw [if_pos hg, sub_self, abs_zero]
      positivity
    · have hbad : ¬ Disjoint (support B A) (support B A') ∨
          ¬ Disjoint (support B D) (support B D') := by
        by_contra hcon
        push_neg at hcon
        exact hg ⟨(gate_iff_disjoint B A A').mpr hcon.1,
          (gate_iff_disjoint B D D').mpr hcon.2⟩
      rw [if_neg hg, zero_sub, abs_neg]
      rcases hbad with h | h
      · rw [if_pos h]
        have h2 : (0:ℝ) ≤ (if ¬ Disjoint (support B D) (support B D') then
            C * (|pureProd B A| * |pureProd B A'| * (|pureProd B D| * |pureProd B D'|))
              else 0) := by
          by_cases h3 : ¬ Disjoint (support B D) (support B D')
          · rw [if_pos h3]; positivity
          · rw [if_neg h3]
        linarith [hSbound]
      · rw [if_pos h]
        have h2 : (0:ℝ) ≤ (if ¬ Disjoint (support B A) (support B A') then
            C * (|pureProd B A| * |pureProd B A'| * (|pureProd B D| * |pureProd B D'|))
              else 0) := by
          by_cases h3 : ¬ Disjoint (support B A) (support B A')
          · rw [if_pos h3]; positivity
          · rw [if_neg h3]
        linarith [hSbound]
  refine habs.trans (le_of_eq ?_)
  have hadd : (∑ A : Fin m₁ → B.Place, ∑ A' : Fin m₂ → B.Place,
        ∑ D : Fin n₁ → B.Place, ∑ D' : Fin n₂ → B.Place,
        ((if ¬ Disjoint (support B A) (support B A') then
            C * (|pureProd B A| * |pureProd B A'| * (|pureProd B D| * |pureProd B D'|)) else 0)
          + (if ¬ Disjoint (support B D) (support B D') then
            C * (|pureProd B A| * |pureProd B A'| * (|pureProd B D| * |pureProd B D'|))
              else 0)))
      = (∑ A : Fin m₁ → B.Place, ∑ A' : Fin m₂ → B.Place,
          ∑ D : Fin n₁ → B.Place, ∑ D' : Fin n₂ → B.Place,
          (if ¬ Disjoint (support B A) (support B A') then
            C * (|pureProd B A| * |pureProd B A'| * (|pureProd B D| * |pureProd B D'|))
              else 0))
        + (∑ A : Fin m₁ → B.Place, ∑ A' : Fin m₂ → B.Place,
            ∑ D : Fin n₁ → B.Place, ∑ D' : Fin n₂ → B.Place,
            (if ¬ Disjoint (support B D) (support B D') then
              C * (|pureProd B A| * |pureProd B A'| * (|pureProd B D| * |pureProd B D'|))
                else 0)) := by
    simp only [Finset.sum_add_distrib]
  rw [hadd,
    sum_pair_factor (α := Fin m₁ → B.Place) (β := Fin m₂ → B.Place)
      (γ := Fin n₁ → B.Place) (ι := Fin n₂ → B.Place) C
      (fun A A' => |pureProd B A| * |pureProd B A'|)
      (fun D D' => |pureProd B D| * |pureProd B D'|)
      (fun A A' => ¬ Disjoint (support B A) (support B A')),
    sum_pair_factor' (α := Fin m₁ → B.Place) (β := Fin m₂ → B.Place)
      (γ := Fin n₁ → B.Place) (ι := Fin n₂ → B.Place) C
      (fun A A' => |pureProd B A| * |pureProd B A'|)
      (fun D D' => |pureProd B D| * |pureProd B D'|)
      (fun D D' => ¬ Disjoint (support B D) (support B D'))]
  ring

/-- A bounded function has bounded evaluation against atoms of bounded
mass: `Atoms.perturb` against the zero function. -/
theorem eval_abs_le {A : Atoms} {a : ℝ} (h : A.On a) (hm : ∑ i, A.w i ≤ a+1) {e : ℝ}
    (he : 0 ≤ e) {u : ℝ → ℝ} (hu : ∀ t ∈ Set.Icc (0:ℝ) a, |u t| ≤ e) :
    |A.eval u| ≤ (a+1)*e := by
  have h0 : A.eval (fun _ => (0:ℝ)) = 0 := by
    rw [Atoms.eval]
    exact Finset.sum_eq_zero fun i _ => by ring
  have hp := Atoms.perturb h hm he (u := u) (v := fun _ => (0:ℝ)) (by simpa using hu)
  rwa [h0, sub_zero] at hp

/-- The whole weight of a pair of tuples, bounded by the two orders'
weights. -/
theorem pair_abs_total_le {w : ℝ} (hw : 0 ≤ w) (m₁ m₂ : ℕ)
    (hlev : ∀ m, m ≤ max m₁ m₂ → (∑ j : B.Place,
      coordLog B.J j.val ^ (m+1) / (B.p j - 1)) ≤ w) :
    (∑ A : Fin m₁ → B.Place, ∑ A' : Fin m₂ → B.Place,
        |pureProd B A| * |pureProd B A'|)
      ≤ absWeightBound w m₁ * absWeightBound w m₂ := by
  classical
  have h1 := pure_abs_sum_le' B hw m₁ (fun i hi => hlev i (hi.trans (le_max_left _ _)))
  have h2 := pure_abs_sum_le' B hw m₂ (fun i hi => hlev i (hi.trans (le_max_right _ _)))
  have hn2 : (0:ℝ) ≤ ∑ A' : Fin m₂ → B.Place, |pureProd B A'| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc (∑ A : Fin m₁ → B.Place, ∑ A' : Fin m₂ → B.Place,
        |pureProd B A| * |pureProd B A'|)
      = (∑ A : Fin m₁ → B.Place, |pureProd B A|) *
        (∑ A' : Fin m₂ → B.Place, |pureProd B A'|) := (Finset.sum_mul_sum _ _ _ _).symm
    _ ≤ absWeightBound w m₁ * absWeightBound w m₂ :=
        mul_le_mul h1 h2 hn2 (absWeightBound_nonneg hw m₁)

/-- A sum over the subsets of a finite index set whose summand depends
only on the size collapses into binomial coefficients. -/
theorem sum_card_choose {m : ℕ} (F : ℕ → ℝ) :
    (∑ K : Finset (Fin m), F K.card)
      = ∑ s ∈ Finset.range (m+1), (m.choose s : ℝ) * F s := by
  classical
  have h1 : (∑ K : Finset (Fin m), F K.card)
      = ∑ K ∈ (univ : Finset (Fin m)).powerset, F K.card := by
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext K
    simp [Finset.mem_powerset]
  rw [h1, Finset.sum_powerset_apply_card, Finset.card_univ, Fintype.card_fin]
  exact Finset.sum_congr rfl fun s _ => by rw [nsmul_eq_mul]

/-- The size of the complement of a subset. -/
theorem card_sdiff_univ {m : ℕ} (K : Finset (Fin m)) :
    (univ \ K).card = m - K.card := by
  rw [Finset.card_sdiff (Finset.subset_univ K), Finset.card_univ, Fintype.card_fin]

/-- **The pairs of (21.5) whose supports meet contribute no more than
their weight.**  Each configuration of such a pair is bounded by the
evaluation's own bound, and a pair of orders has at most `2^M 2^N`
configurations. -/
theorem nonpure_config_le {C : ℝ} (hC : 0 ≤ C) (Φ : ℝ → ℝ → ℝ) (m n : ℕ)
    (hΦ : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → |Φ u v| ≤ C) :
    |∑ c : Fin m → B.Place, ∑ e ∈ (univ : Finset (Fin n → B.Place)).filter
        (fun e => ¬ Disjoint (support B c) (support B e)),
        pureProd B c * pureProd B e *
          (∑ T₁ ∈ (support B c).powerset, ∑ T₂ ∈ (support B e).powerset,
            Φ ((∑ j ∈ T₁, coordLog B.J j.val) + ∑ j ∈ T₂, coordLog B.J j.val)
              ((∑ j ∈ support B c \ T₁, coordLog B.J j.val)
                + ∑ j ∈ support B e \ T₂, coordLog B.J j.val))|
      ≤ (2^m * 2^n * C) * ∑ c : Fin m → B.Place,
          ∑ e ∈ (univ : Finset (Fin n → B.Place)).filter
            (fun e => ¬ Disjoint (support B c) (support B e)),
          |pureProd B c| * |pureProd B e| := by
  classical
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  have hinner : |∑ T₁ ∈ (support B c).powerset, ∑ T₂ ∈ (support B e).powerset,
      Φ ((∑ j ∈ T₁, coordLog B.J j.val) + ∑ j ∈ T₂, coordLog B.J j.val)
        ((∑ j ∈ support B c \ T₁, coordLog B.J j.val)
          + ∑ j ∈ support B e \ T₂, coordLog B.J j.val)|
      ≤ 2^m * 2^n * C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hrow : ∀ T₁ ∈ (support B c).powerset,
        |∑ T₂ ∈ (support B e).powerset,
          Φ ((∑ j ∈ T₁, coordLog B.J j.val) + ∑ j ∈ T₂, coordLog B.J j.val)
            ((∑ j ∈ support B c \ T₁, coordLog B.J j.val)
              + ∑ j ∈ support B e \ T₂, coordLog B.J j.val)| ≤ 2^n * C := by
      intro T₁ _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (fun T₂ _ => hΦ _ _
        (add_nonneg (Finset.sum_nonneg fun j _ => coordLog_place_nonneg B j)
          (Finset.sum_nonneg fun j _ => coordLog_place_nonneg B j))
        (add_nonneg (Finset.sum_nonneg fun j _ => coordLog_place_nonneg B j)
          (Finset.sum_nonneg fun j _ => coordLog_place_nonneg B j)))).trans ?_
      rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hC
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (support_card_le B e)
    refine (Finset.sum_le_sum hrow).trans ?_
    rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hC
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (support_card_le B c)
  rw [abs_mul, abs_mul]
  calc |pureProd B c| * |pureProd B e| *
        |∑ T₁ ∈ (support B c).powerset, ∑ T₂ ∈ (support B e).powerset,
          Φ ((∑ j ∈ T₁, coordLog B.J j.val) + ∑ j ∈ T₂, coordLog B.J j.val)
            ((∑ j ∈ support B c \ T₁, coordLog B.J j.val)
              + ∑ j ∈ support B e \ T₂, coordLog B.J j.val)|
      ≤ |pureProd B c| * |pureProd B e| * (2^m * 2^n * C) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = (2^m * 2^n * C) * (|pureProd B c| * |pureProd B e|) := by ring

/-- **The weight of the tuples, each charged the inverse factors of its
own places.**  Charging the place instead of the tuple, `place_weight_le`
gives each place one inverse factor and one logarithm, so what is left is
the inverse factor squared against the logarithm. -/
theorem place_sum_weight_le {w : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ a) (nn : ℕ)
    (hlev : ∀ m, m ≤ nn → (∑ j : B.Place,
      coordLog B.J j.val ^ (m+1) / (B.p j - 1)) ≤ w)
    (hla : ∀ j : B.Place, coordLog B.J j.val ≤ a) :
    (∑ t : Fin nn → B.Place, |pureProd B t| * ∑ j ∈ support B t, 1/(B.p j - 1))
      ≤ (∑ j : B.Place, coordLog B.J j.val / (B.p j - 1) * (1/(B.p j - 1))) *
        placeWeightConst a w nn := by
  classical
  have hexp : ∀ t : Fin nn → B.Place,
      |pureProd B t| * (∑ j ∈ support B t, 1/(B.p j - 1))
      = ∑ j : B.Place, (if j ∈ support B t then
          |pureProd B t| * (1/(B.p j - 1)) else 0) := by
    intro t
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp
  rw [Finset.sum_congr rfl fun t _ => hexp t, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have hpj : (0:ℝ) < B.p j - 1 := place_sub_pos B j
  have hinv : (0:ℝ) ≤ 1/(B.p j - 1) := by positivity
  have hpw := place_weight_le B hw ha nn hlev hla j
  calc (∑ t : Fin nn → B.Place, (if j ∈ support B t then
        |pureProd B t| * (1/(B.p j - 1)) else 0))
      = (∑ t ∈ (univ : Finset (Fin nn → B.Place)).filter
          (fun t => j ∈ support B t), |pureProd B t|) * (1/(B.p j - 1)) := by
        rw [Finset.sum_filter, Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ => by split <;> simp
    _ ≤ (coordLog B.J j.val / (B.p j - 1) * placeWeightConst a w nn) *
        (1/(B.p j - 1)) := mul_le_mul_of_nonneg_right hpw hinv
    _ = coordLog B.J j.val / (B.p j - 1) * (1/(B.p j - 1)) *
        placeWeightConst a w nn := by ring

/-- The weight of a tuple, place by place. -/
theorem pureProd_abs_multi {n : ℕ} (t : Fin n → B.Place) :
    |pureProd B t|
      = ∏ j ∈ support B t, coordLog B.J j.val ^ multi t j / (B.p j - 1) := by
  classical
  rw [pureProd_abs B t, ← prod_mult_pow B t (fun j => coordLog B.J j.val),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [mult_eq_multi B t j]; ring

/-- The total multiplicity of a tuple over its own support. -/
theorem multi_support_sum {n : ℕ} (t : Fin n → B.Place) :
    (∑ j ∈ support B t, multi t j) = n := by
  classical
  refine Eq.trans ?_ (mult_sum B t)
  exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
    simpa [mem_support, mult_eq_multi] using hj

/-- **The weight of a block of (21.5) against the weight of the
concatenated tuple.**  The block weight of `block_prod_overlap` carries,
at each prime, the logarithm to the joint multiplicity over the inverse
factor -- which is the weight of the concatenation -- together with a
bounded combinatorial factor. -/
theorem block_weight_le {m n : ℕ} (c : Fin m → B.Place) (e : Fin n → B.Place) :
    (∏ j ∈ jointSupport B c e,
        ((2*coordLog B.J j.val)^(multi c j + multi e j) +
          3*coordLog B.J j.val^(multi c j + multi e j))/(B.p j - 1))
      ≤ 8^(m+n) * |pureProd B (Fin.append c e)| := by
  classical
  have hsupp : jointSupport B c e = support B (Fin.append c e) :=
    (support_append B c e).symm
  have hk : ∀ j : B.Place, multi (Fin.append c e) j = multi c j + multi e j :=
    multi_append B c e
  have hfac : ∀ j ∈ support B (Fin.append c e),
      ((2*coordLog B.J j.val)^(multi (Fin.append c e) j) +
          3*coordLog B.J j.val^(multi (Fin.append c e) j))/(B.p j - 1)
        = (2^(multi (Fin.append c e) j) + 3) *
          (coordLog B.J j.val ^ (multi (Fin.append c e) j) / (B.p j - 1)) := by
    intro j _
    rw [mul_pow]
    ring
  have hrw : (∏ j ∈ jointSupport B c e,
      ((2*coordLog B.J j.val)^(multi c j + multi e j) +
        3*coordLog B.J j.val^(multi c j + multi e j))/(B.p j - 1))
      = (∏ j ∈ support B (Fin.append c e),
          ((2:ℝ)^(multi (Fin.append c e) j) + 3)) * |pureProd B (Fin.append c e)| := by
    rw [pureProd_abs_multi B (Fin.append c e), ← Finset.prod_mul_distrib, hsupp]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [← hk j]
    exact hfac j hj
  rw [hrw]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hcard := support_card_le B (Fin.append c e)
  have hsum := multi_support_sum B (Fin.append c e)
  calc (∏ j ∈ support B (Fin.append c e),
        ((2:ℝ)^(multi (Fin.append c e) j) + 3))
      ≤ ∏ j ∈ support B (Fin.append c e),
          (4 * (2:ℝ)^(multi (Fin.append c e) j)) := by
        refine Finset.prod_le_prod (fun j _ => by positivity) fun j _ => ?_
        have h1 : (1:ℝ) ≤ 2^(multi (Fin.append c e) j) :=
          one_le_pow₀ (by norm_num)
        linarith
    _ = 4^(support B (Fin.append c e)).card * (2:ℝ)^(m+n) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const,
          Finset.prod_pow_eq_pow_sum, hsum]
    _ ≤ 4^(m+n) * (2:ℝ)^(m+n) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact pow_le_pow_right₀ (by norm_num) hcard
    _ = 8^(m+n) := by rw [← mul_pow]; norm_num

/-- Every prime of the joint support carries a derivative. -/
theorem jointSupport_mult {m n : ℕ} (c : Fin m → B.Place) (e : Fin n → B.Place) :
    ∀ j ∈ jointSupport B c e, ¬(multi c j = 0 ∧ multi e j = 0) := by
  classical
  intro j hj hcon
  simp only [jointSupport] at hj
  rcases Finset.mem_union.mp hj with h | h
  · simp [mem_support, mult_eq_multi, hcon.1] at h
  · simp [mem_support, mult_eq_multi, hcon.2] at h

/-- **What the overlap configurations of (21.5) cost.**  A configuration
whose two subsets share a prime loses an inverse factor at that prime
(`block_prod_overlap`); the inverse factor is no larger than the sum of
the inverse factors over the joint support, the block weight is the
weight of the concatenated tuple up to a bounded factor
(`block_weight_le`), and a pair of subsets of the joint support has at
most `4^(m+n)` configurations. -/
theorem overlap_config_le {C : ℝ} (hC : 0 ≤ C) {m n : ℕ}
    (c : Fin m → B.Place) (e : Fin n → B.Place)
    (F : Finset B.Place → Finset B.Place → ℝ) (hF : ∀ Tu Tv, |F Tu Tv| ≤ C) :
    |∑ q ∈ ((jointSupport B c e).powerset ×ˢ (jointSupport B c e).powerset).filter
        (fun q => ∃ j ∈ jointSupport B c e, j ∈ q.1 ∧ j ∈ q.2),
      (∏ j ∈ jointSupport B c e, blockVal (coordLog B.J j.val) (B.p j)
          (multi c j) (multi e j) (decide (j ∈ q.1)) (decide (j ∈ q.2))) * F q.1 q.2|
      ≤ (4^(m+n) * 8^(m+n) * C) *
        (|pureProd B (Fin.append c e)| * ∑ j ∈ jointSupport B c e, 1/(B.p j - 1)) := by
  classical
  set S : Finset B.Place := jointSupport B c e with hSdef
  set Inv : ℝ := ∑ j ∈ S, 1/(B.p j - 1) with hInv
  have hInv0 : 0 ≤ Inv := by
    refine Finset.sum_nonneg fun j _ => ?_
    have := place_sub_pos B j
    positivity
  have hS := jointSupport_mult B c e
  have hwt := block_weight_le B c e
  have hterm : ∀ q ∈ (S.powerset ×ˢ S.powerset).filter
      (fun q => ∃ j ∈ S, j ∈ q.1 ∧ j ∈ q.2),
      |(∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j)
          (multi c j) (multi e j) (decide (j ∈ q.1)) (decide (j ∈ q.2))) * F q.1 q.2|
        ≤ (8^(m+n) * |pureProd B (Fin.append c e)|) * Inv * C := by
    intro q hq
    obtain ⟨j₀, hj₀, hu, hv⟩ := (Finset.mem_filter.mp hq).2
    rw [abs_mul]
    have h1 := block_prod_overlap B (multi c) (multi e) S hS q.1 q.2 hj₀ hu hv
    have h2 : 1/(B.p j₀ - 1) ≤ Inv := by
      refine Finset.single_le_sum (f := fun j => 1/(B.p j - 1)) (fun j _ => ?_) hj₀
      have := place_sub_pos B j
      positivity
    have hwt0 : (0:ℝ) ≤ ∏ j ∈ S, ((2*coordLog B.J j.val)^(multi c j + multi e j) +
        3*coordLog B.J j.val^(multi c j + multi e j))/(B.p j - 1) := by
      refine Finset.prod_nonneg fun j _ => ?_
      have hp := place_sub_pos B j
      have hl := coordLog_place_nonneg B j
      positivity
    have hblock : |∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j)
        (multi c j) (multi e j) (decide (j ∈ q.1)) (decide (j ∈ q.2))|
          ≤ (8^(m+n) * |pureProd B (Fin.append c e)|) * Inv := by
      refine h1.trans ?_
      have hstep : (∏ j ∈ S, ((2*coordLog B.J j.val)^(multi c j + multi e j) +
          3*coordLog B.J j.val^(multi c j + multi e j))/(B.p j - 1)) * (1/(B.p j₀ - 1))
          ≤ (∏ j ∈ S, ((2*coordLog B.J j.val)^(multi c j + multi e j) +
            3*coordLog B.J j.val^(multi c j + multi e j))/(B.p j - 1)) * Inv :=
        mul_le_mul_of_nonneg_left h2 hwt0
      refine hstep.trans ?_
      exact mul_le_mul_of_nonneg_right hwt hInv0
    exact mul_le_mul hblock (hF q.1 q.2) (abs_nonneg _)
      (mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) hInv0)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (((S.powerset ×ˢ S.powerset).filter
      (fun q => ∃ j ∈ S, j ∈ q.1 ∧ j ∈ q.2)).card : ℝ) ≤ 4^(m+n) := by
    have hc1 : ((S.powerset ×ˢ S.powerset).filter
        (fun q => ∃ j ∈ S, j ∈ q.1 ∧ j ∈ q.2)).card ≤ 4^(m+n) := by
      have hsc : S.card ≤ m + n := by
        have hSe : S = support B (Fin.append c e) := by
          simp only [hSdef, jointSupport, support_append]
        rw [hSe]
        exact support_card_le B (Fin.append c e)
      calc ((S.powerset ×ˢ S.powerset).filter
            (fun q => ∃ j ∈ S, j ∈ q.1 ∧ j ∈ q.2)).card
          ≤ (S.powerset ×ˢ S.powerset).card := Finset.card_filter_le _ _
        _ = 2^S.card * 2^S.card := by rw [Finset.card_product, Finset.card_powerset]
        _ = 4^S.card := by rw [← mul_pow]; norm_num
        _ ≤ 4^(m+n) := Nat.pow_le_pow_right (by norm_num) hsc
    exact_mod_cast hc1
  have hK0 : (0:ℝ) ≤ (8^(m+n) * |pureProd B (Fin.append c e)|) * Inv * C :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) hInv0) hC
  calc (((S.powerset ×ˢ S.powerset).filter
        (fun q => ∃ j ∈ S, j ∈ q.1 ∧ j ∈ q.2)).card : ℝ) *
          ((8^(m+n) * |pureProd B (Fin.append c e)|) * Inv * C)
      ≤ 4^(m+n) * ((8^(m+n) * |pureProd B (Fin.append c e)|) * Inv * C) :=
        mul_le_mul_of_nonneg_right hcard hK0
    _ = (4^(m+n) * 8^(m+n) * C) * (|pureProd B (Fin.append c e)| * Inv) := by ring

/-- **What the correction of (21.5) costs.**  The correction of
`mixed_exact` is already small at each configuration (`corr_pair_le`:
the sum of the inverse factors over the joint support, against the mass
of the box), the block product is the weight of the concatenated tuple up
to a bounded factor, and a pair of subsets of the joint support has at
most `4^(m+n)` configurations. -/
theorem corr_config_le {g f : ℝ → ℝ} {G Fb : ℝ} (hG0 : 0 ≤ G) (hF0 : 0 ≤ Fb)
    (hG : ∀ x, 0 ≤ x → |g x| ≤ G) (hF : ∀ x, 0 ≤ x → |f x| ≤ Fb)
    (ha : 0 ≤ a) (hmt : totalMass B ≤ a + 1) {m n : ℕ}
    (c : Fin m → B.Place) (e : Fin n → B.Place) :
    |∑ q ∈ (jointSupport B c e).powerset ×ˢ (jointSupport B c e).powerset,
      (∏ j ∈ jointSupport B c e, blockVal (coordLog B.J j.val) (B.p j)
          (multi c j) (multi e j) (decide (j ∈ q.1)) (decide (j ∈ q.2))) *
        corrPairSet B g f (∑ j ∈ q.1, coordLog B.J j.val)
          (∑ j ∈ q.2, coordLog B.J j.val) (jointSupport B c e)|
      ≤ (4^(m+n) * 8^(m+n) * (G * Fb * (a+1))) *
        (|pureProd B (Fin.append c e)| * ∑ j ∈ jointSupport B c e, 1/(B.p j - 1)) := by
  classical
  set S : Finset B.Place := jointSupport B c e with hSdef
  set Inv : ℝ := ∑ j ∈ S, 1/(B.p j - 1) with hInv
  have hInv0 : 0 ≤ Inv := by
    refine Finset.sum_nonneg fun j _ => ?_
    have := place_sub_pos B j
    positivity
  have hS := jointSupport_mult B c e
  have hwt := block_weight_le B c e
  have hwt0 : (0:ℝ) ≤ ∏ j ∈ S, ((2*coordLog B.J j.val)^(multi c j + multi e j) +
      3*coordLog B.J j.val^(multi c j + multi e j))/(B.p j - 1) := by
    refine Finset.prod_nonneg fun j _ => ?_
    have hp := place_sub_pos B j
    have hl := coordLog_place_nonneg B j
    positivity
  have hterm : ∀ q ∈ S.powerset ×ˢ S.powerset,
      |(∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j)
          (multi c j) (multi e j) (decide (j ∈ q.1)) (decide (j ∈ q.2))) *
        corrPairSet B g f (∑ j ∈ q.1, coordLog B.J j.val)
          (∑ j ∈ q.2, coordLog B.J j.val) S|
        ≤ (8^(m+n) * |pureProd B (Fin.append c e)|) * ((G * Fb) * Inv * (a+1)) := by
    intro q _
    rw [abs_mul]
    have hb : |∏ j ∈ S, blockVal (coordLog B.J j.val) (B.p j)
        (multi c j) (multi e j) (decide (j ∈ q.1)) (decide (j ∈ q.2))|
          ≤ 8^(m+n) * |pureProd B (Fin.append c e)| :=
      (block_prod_bound B (multi c) (multi e) S hS _ _).trans hwt
    have hu : (0:ℝ) ≤ ∑ j ∈ q.1, coordLog B.J j.val :=
      Finset.sum_nonneg fun j _ => coordLog_place_nonneg B j
    have hv : (0:ℝ) ≤ ∑ j ∈ q.2, coordLog B.J j.val :=
      Finset.sum_nonneg fun j _ => coordLog_place_nonneg B j
    have hc1 := corr_pair_le B hG0 hF0 hG hF hu hv S
    have hc2 : |corrPairSet B g f (∑ j ∈ q.1, coordLog B.J j.val)
        (∑ j ∈ q.2, coordLog B.J j.val) S| ≤ (G * Fb) * Inv * (a+1) := by
      refine hc1.trans ?_
      exact mul_le_mul_of_nonneg_left hmt (mul_nonneg (mul_nonneg hG0 hF0) hInv0)
    exact mul_le_mul hb hc2 (abs_nonneg _)
      (mul_nonneg (by positivity) (abs_nonneg _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hsc : S.card ≤ m + n := by
    have hSe : S = support B (Fin.append c e) := by
      simp only [hSdef, jointSupport, support_append]
    rw [hSe]
    exact support_card_le B (Fin.append c e)
  have hcard : ((S.powerset ×ˢ S.powerset).card : ℝ) ≤ 4^(m+n) := by
    have hc1 : (S.powerset ×ˢ S.powerset).card ≤ 4^(m+n) := by
      calc (S.powerset ×ˢ S.powerset).card = 2^S.card * 2^S.card := by
            rw [Finset.card_product, Finset.card_powerset]
        _ = 4^S.card := by rw [← mul_pow]; norm_num
        _ ≤ 4^(m+n) := Nat.pow_le_pow_right (by norm_num) hsc
    exact_mod_cast hc1
  have hK0 : (0:ℝ) ≤ (8^(m+n) * |pureProd B (Fin.append c e)|) *
      ((G * Fb) * Inv * (a+1)) := by
    refine mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg hG0 hF0) hInv0) (by linarith)
  calc ((S.powerset ×ˢ S.powerset).card : ℝ) *
        ((8^(m+n) * |pureProd B (Fin.append c e)|) * ((G * Fb) * Inv * (a+1)))
      ≤ 4^(m+n) * ((8^(m+n) * |pureProd B (Fin.append c e)|) *
          ((G * Fb) * Inv * (a+1))) := mul_le_mul_of_nonneg_right hcard hK0
    _ = (4^(m+n) * 8^(m+n) * (G * Fb * (a+1))) *
        (|pureProd B (Fin.append c e)| * Inv) := by ring

/-- **The object of (21.4) collapses.**  Every composition of `n` into
positive parts lands on one and the same `n`-fold average
(`nestedInt_factorial`), the factorials telling the compositions apart,
so the whole object is that average against the numbers of `cancelSeq`. -/
theorem tupleInt_collapse {a : ℝ} (ha : 0 < a) (n : ℕ) {F : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hV : VanishPast a F) {x : ℝ} (hx : 0 ≤ x) :
    tupleInt a n F x
      = (-1:ℝ)^n * ((n.factorial : ℝ) * cancelSeq n) * iterAvg a n F x := by
  classical
  have hval : ∀ s : ℕ, (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter
        (fun c => ∀ r, c r ≠ 0),
      (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
        nestedInt a (List.ofFn (fun r => c r - 1)) F x)
      = (n.factorial : ℝ) * compSum s n * iterAvg a n F x := by
    intro s
    rw [← multinomial_factorial_sum s n, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hpos : ∀ d ∈ List.ofFn c, 1 ≤ d := by
      intro d hd
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hd
      exact Nat.one_le_iff_ne_zero.mpr ((Finset.mem_filter.mp hc).2 r)
    have hsum : ∑ r : Fin s, c r = n :=
      (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hc).1).1
    have hmap : (List.ofFn c).map (fun d => d - 1) = List.ofFn (fun r => c r - 1) := by
      rw [List.map_ofFn]
      rfl
    have hfac := nestedInt_factorial ha (List.ofFn c) hpos F hF hV x hx
    rw [hmap] at hfac
    rw [hfac, List.map_ofFn, List.prod_ofFn, List.sum_ofFn, hsum]
    simp only [Function.comp_apply]
    ring
  have hstep : ∀ s ∈ Finset.range (n+1),
      ((-1:ℝ)^s / (s.factorial : ℝ)) *
          ∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter
            (fun c => ∀ r, c r ≠ 0),
            (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
              nestedInt a (List.ofFn (fun r => c r - 1)) F x
        = ((-1:ℝ)^s / (s.factorial : ℝ)) * ((n.factorial : ℝ) * compSum s n) *
          iterAvg a n F x := by
    intro s _
    rw [hval s]
    ring
  rw [tupleInt, Finset.sum_congr rfl hstep, ← Finset.sum_mul]
  have hc : (∑ s ∈ Finset.range (n+1),
      ((-1:ℝ)^s / (s.factorial : ℝ)) * ((n.factorial : ℝ) * compSum s n))
      = (n.factorial : ℝ) * cancelSeq n := by
    rw [cancelSeq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [hc]
  ring

/-- At order zero the object of (21.4) is the test itself. -/
theorem tupleInt_zero_eq {a : ℝ} (ha : 0 < a) {F : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hV : VanishPast a F) {x : ℝ} (hx : 0 ≤ x) :
    tupleInt a 0 F x = F x := by
  rw [tupleInt_collapse ha 0 hF hV hx, cancelSeq_zero]
  show (-1:ℝ)^(0:ℕ) * (((Nat.factorial 0 : ℕ) : ℝ) * 1) * F x = F x
  norm_num

/-- At order one it is the average of the test over the window. -/
theorem tupleInt_one_eq {a : ℝ} (ha : 0 < a) {F : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hV : VanishPast a F) {x : ℝ} (hx : 0 ≤ x) :
    tupleInt a 1 F x = shiftPow a 0 F x := by
  rw [tupleInt_collapse ha 1 hF hV hx, cancelSeq_one]
  show (-1:ℝ)^(1:ℕ) * (((Nat.factorial 1 : ℕ) : ℝ) * (-1)) * shiftPow a 0 F x
    = shiftPow a 0 F x
  norm_num

/-- **Beyond order one the object of (21.4) vanishes.**  This is the
cancellation of `cancelSeq`: the orders two and above contribute
nothing, which is why only the first two derivatives survive in the
coefficients of (21.5). -/
theorem tupleInt_two_le {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n) {F : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hV : VanishPast a F) {x : ℝ} (hx : 0 ≤ x) :
    tupleInt a n F x = 0 := by
  rw [tupleInt_collapse ha n hF hV hx, cancelSeq_eq]
  rcases n with _ | _ | m
  · omega
  · omega
  · norm_num

/-- The second derivative of the power basis in the first variable. -/
theorem xx_pow (m n : ℕ) (u v : ℝ) :
    DiffTrace.X (DiffTrace.X DiffTrace.power) m n u v
      = (m:ℝ)*(((m-1:ℕ):ℝ)*u^(m-2))*v^n := by
  change -deriv (fun t => DiffTrace.X DiffTrace.power m n t v) u = _
  simp [DiffTrace.x_pow, deriv_mul_const, Nat.sub_sub]

/-- Two derivatives in the first variable and one in the second. -/
theorem xxy_pow (m n : ℕ) (u v : ℝ) :
    DiffTrace.X (DiffTrace.X (DiffTrace.Y DiffTrace.power)) m n u v
      = -((m:ℝ)*(((m-1:ℕ):ℝ)*u^(m-2))*((n:ℝ)*v^(n-1))) := by
  change -deriv (fun t => DiffTrace.X (DiffTrace.Y DiffTrace.power) m n t v) u = _
  simp [DiffTrace.xy_pow, deriv_mul_const, Nat.sub_sub]

/-- Two derivatives in each variable. -/
theorem xxyy_pow (m n : ℕ) (u v : ℝ) :
    DiffTrace.X (DiffTrace.X (DiffTrace.Y (DiffTrace.Y DiffTrace.power))) m n u v
      = (m:ℝ)*(((m-1:ℕ):ℝ)*u^(m-2))*((n:ℝ)*(((n-1:ℕ):ℝ)*v^(n-2))) := by
  change -deriv (fun t => DiffTrace.X (DiffTrace.Y (DiffTrace.Y DiffTrace.power)) m n t v) u = _
  simp [DiffTrace.xyy_pow, deriv_mul_const, Nat.sub_sub]

/-- **The residue pairing against a monomial of the power basis.**  Each
of the eight derivatives of `Bi.pair` is read off the power basis at the
origin; a monomial of degree three or more in either variable therefore
pairs to nothing. -/
theorem pair_power_eval (Bi : QuadraticTwists.Residue.Bi) (m n : ℕ) :
    Bi.pair (DiffTrace.power m n)
      = Bi.a * ((0:ℝ)^m * 0^n)
        + Bi.b * (-((m:ℝ)*(0:ℝ)^(m-1)*0^n) + -((0:ℝ)^m*((n:ℝ)*(0:ℝ)^(n-1))))
        + Bi.c * ((m:ℝ)*(((m-1:ℕ):ℝ)*(0:ℝ)^(m-2))*0^n
            + (0:ℝ)^m*((n:ℝ)*(((n-1:ℕ):ℝ)*(0:ℝ)^(n-2))))
        + Bi.d * ((m:ℝ)*(0:ℝ)^(m-1)*((n:ℝ)*(0:ℝ)^(n-1)))
        + Bi.e * (-((m:ℝ)*(((m-1:ℕ):ℝ)*(0:ℝ)^(m-2))*((n:ℝ)*(0:ℝ)^(n-1)))
            + -((m:ℝ)*(0:ℝ)^(m-1)*((n:ℝ)*(((n-1:ℕ):ℝ)*(0:ℝ)^(n-2)))))
        + Bi.f * ((m:ℝ)*(((m-1:ℕ):ℝ)*(0:ℝ)^(m-2))*((n:ℝ)*(((n-1:ℕ):ℝ)*(0:ℝ)^(n-2)))) := by
  show Bi.a * DiffTrace.power m n 0 0
      + Bi.b * (DiffTrace.X DiffTrace.power m n 0 0
          + DiffTrace.Y DiffTrace.power m n 0 0)
      + Bi.c * (DiffTrace.X (DiffTrace.X DiffTrace.power) m n 0 0
          + DiffTrace.Y (DiffTrace.Y DiffTrace.power) m n 0 0)
      + Bi.d * DiffTrace.X (DiffTrace.Y DiffTrace.power) m n 0 0
      + Bi.e * (DiffTrace.X (DiffTrace.X (DiffTrace.Y DiffTrace.power)) m n 0 0
          + DiffTrace.X (DiffTrace.Y (DiffTrace.Y DiffTrace.power)) m n 0 0)
      + Bi.f * DiffTrace.X (DiffTrace.X (DiffTrace.Y (DiffTrace.Y DiffTrace.power))) m n 0 0
    = _
  rw [DiffTrace.x_pow, DiffTrace.y_pow, xx_pow, DiffTrace.yy_pow, DiffTrace.xy_pow,
    xxy_pow, DiffTrace.xyy_pow, xxyy_pow]
  have hpow : DiffTrace.power m n 0 0 = (0:ℝ)^m * 0^n := rfl
  rw [hpow]

/-- A test that vanishes past the window keeps its tail integral
vanishing past the window. -/
theorem J_vanishPast {a : ℝ} {F : ℝ → ℝ} (hV : VanishPast a F) :
    VanishPast a (Rank.J a F) := by
  intro x hx
  show (∫ t in x..a, F t) = 0
  have hcong : Set.EqOn F 0 (Set.uIcc x a) := by
    intro t ht
    rw [Set.uIcc_of_ge hx] at ht
    exact hV t ht.1
  rw [intervalIntegral.integral_congr hcong]
  simp

/-- **The window average is the tail integral.**  On the window the
average of a test over the shifted window and its tail integral agree,
because the part of the shifted window beyond the window carries nothing.
This is what matches the objects of (21.4) with the derivatives of
`rankB`. -/
theorem shiftPow_zero_eq_J {a : ℝ} {F : ℝ → ℝ} (hF : Continuous F)
    (hV : VanishPast a F) {x : ℝ} (hx : 0 ≤ x) :
    shiftPow a 0 F x = Rank.J a F x := by
  have hzero : (∫ t in (a:ℝ)..(x+a), F t) = 0 := by
    have hcong : Set.EqOn F (fun _ => (0:ℝ)) (Set.uIcc a (x+a)) := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith : a ≤ x + a)] at ht
      exact hV t ht.1
    rw [intervalIntegral.integral_congr (μ := MeasureTheory.volume) hcong,
      intervalIntegral.integral_zero]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (a := x) (b := a) (c := x+a) (f := F) (μ := MeasureTheory.volume)
    (hF.intervalIntegrable x a) (hF.intervalIntegrable a (x+a))
  rw [hzero, add_zero] at hadj
  rw [shiftPow]
  simp only [pow_zero, one_mul]
  rw [intervalIntegral.integral_comp_add_left F x, add_zero]
  show (∫ t in x..(x+a), F t) = ∫ t in x..a, F t
  exact hadj.symm

/-- The twofold window average is the twofold tail integral. -/
theorem iterAvg_two_eq_J {a : ℝ} (ha : 0 < a) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hV : VanishPast a F) {x : ℝ} (hx : 0 ≤ x) :
    shiftPow a 0 (shiftPow a 0 F) x = Rank.J a (Rank.J a F) x := by
  have hFc : Continuous F := hF.continuous
  have hFs : Continuous (shiftPow a 0 F) := (shiftPow_smooth a 0 F hF).continuous
  have hFv : VanishPast a (shiftPow a 0 F) := by
    intro y hy
    rw [shiftPow_zero_eq_J hFc hV (le_trans ha.le hy)]
    exact J_vanishPast hV y hy
  rw [shiftPow_zero_eq_J hFs hFv hx]
  show (∫ t in x..a, shiftPow a 0 F t) = ∫ t in x..a, Rank.J a F t
  refine intervalIntegral.integral_congr fun t ht => ?_
  refine shiftPow_zero_eq_J hFc hV ?_
  rcases le_or_lt x a with hxa | hxa
  · rw [Set.uIcc_of_le hxa] at ht
    exact le_trans hx ht.1
  · rw [Set.uIcc_of_ge hxa.le] at ht
    exact le_trans ha.le ht.1


/-- Two window averages agree when the tests agree on the half-line. -/
theorem shiftPow_zero_congr {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) {F G : ℝ → ℝ}
    (h : ∀ y, 0 ≤ y → F y = G y) : shiftPow a 0 F x = shiftPow a 0 G x := by
  rw [shiftPow, shiftPow]
  refine intervalIntegral.integral_congr (μ := MeasureTheory.volume) fun t ht => ?_
  rw [Set.uIcc_of_le ha.le] at ht
  show t^0 * F (x+t) = t^0 * G (x+t)
  rw [h (x+t) (by linarith [ht.1])]

/-- **The blocks of (21.5), evaluated.**  Each order of the object of
(21.4) is the test, its tail integral, or nothing, so a block of the
limit of `config_limit` is `g`, `J a g`, `J a (J a g)` or zero -- the
very entries of `rankB`. -/
theorem tupleInt_pair_value {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hg : Rank.Test a g)
    (m n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    tupleInt a m (tupleInt a n g) x
      = if m = 0 ∧ n = 0 then g x
        else if (m = 0 ∧ n = 1) ∨ (m = 1 ∧ n = 0) then Rank.J a g x
          else if m = 1 ∧ n = 1 then Rank.J a (Rank.J a g) x
            else 0 := by
  classical
  obtain ⟨hsm, c, hca, hvan⟩ := hg
  have hV : VanishPast a g := fun y hy => hvan y (le_trans hca.le hy)
  have hVn : ∀ j : ℕ, VanishPast a (tupleInt a j g) := fun j y hy =>
    tupleInt_vanish a ha hvan j y (le_trans hca.le hy)
  have hSn : ∀ j : ℕ, ContDiff ℝ ∞ (tupleInt a j g) := fun j => tupleInt_smooth a j hsm
  have hzero : ∀ j : ℕ, 2 ≤ j → ∀ y : ℝ, 0 ≤ y → tupleInt a j g y = 0 :=
    fun j hj y hy => tupleInt_two_le ha hj hsm hV hy
  match m, n with
  | 0, 0 =>
      rw [if_pos (⟨rfl, rfl⟩ : (0:ℕ) = 0 ∧ (0:ℕ) = 0),
        tupleInt_zero_eq ha (hSn 0) (hVn 0) hx, tupleInt_zero_eq ha hsm hV hx]
  | 0, 1 =>
      rw [if_neg (by omega), if_pos (Or.inl ⟨rfl, rfl⟩),
        tupleInt_zero_eq ha (hSn 1) (hVn 1) hx, tupleInt_one_eq ha hsm hV hx,
        shiftPow_zero_eq_J hsm.continuous hV hx]
  | 0, (j+2) =>
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        tupleInt_zero_eq ha (hSn (j+2)) (hVn (j+2)) hx]
      exact hzero (j+2) (by omega) x hx
  | 1, 0 =>
      rw [if_neg (by omega), if_pos (Or.inr ⟨rfl, rfl⟩),
        tupleInt_one_eq ha (hSn 0) (hVn 0) hx]
      rw [shiftPow_zero_congr ha hx (fun y hy => tupleInt_zero_eq ha hsm hV hy)]
      exact shiftPow_zero_eq_J hsm.continuous hV hx
  | 1, 1 =>
      rw [if_neg (by omega), if_neg (by omega), if_pos ⟨rfl, rfl⟩,
        tupleInt_one_eq ha (hSn 1) (hVn 1) hx]
      rw [shiftPow_zero_congr ha hx (fun y hy => tupleInt_one_eq ha hsm hV hy)]
      exact iterAvg_two_eq_J ha hsm hV hx
  | 1, (j+2) =>
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        tupleInt_one_eq ha (hSn (j+2)) (hVn (j+2)) hx]
      rw [shiftPow_zero_congr ha hx (fun y hy => hzero (j+2) (by omega) y hy)]
      rw [shiftPow]
      simp
  | (i+2), n =>
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact tupleInt_two_le ha (by omega) (hSn n) (hVn n) hx

/-- **The integrand of (21.5) against the integrand of the test
coefficient.**  At every point of the window the residue pairing of
`rankB` with a monomial is the alternating binomial sum of the blocks of
(21.4): both vanish beyond the second order, and on the nine surviving
orders the entries match. -/
theorem rank_pair_pointwise {a : ℝ} (ha : 0 < a) {g f : ℝ → ℝ}
    (hg : Rank.Test a g) (hf : Rank.Test a f) (Mn Nn : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (DiffTrace.rankB a g f x).pair (DiffTrace.power Mn Nn)
      = (-1:ℝ)^(Mn+Nn) * ∑ s ∈ Finset.range (Mn+1), ∑ t ∈ Finset.range (Nn+1),
          (Mn.choose s : ℝ) * (Nn.choose t : ℝ) *
            (tupleInt a s (tupleInt a t g) x *
              tupleInt a (Mn - s) (tupleInt a (Nn - t) f) x) := by
  classical
  obtain ⟨hsmg, cg, hcag, hvang⟩ := hg
  obtain ⟨hsmf, cf, hcaf, hvanf⟩ := hf
  have hVg : VanishPast a g := fun y hy => hvang y (le_trans hcag.le hy)
  have hVf : VanishPast a f := fun y hy => hvanf y (le_trans hcaf.le hy)
  have hVng : ∀ j : ℕ, VanishPast a (tupleInt a j g) := fun j y hy =>
    tupleInt_vanish a ha hvang j y (le_trans hcag.le hy)
  have hVnf : ∀ j : ℕ, VanishPast a (tupleInt a j f) := fun j y hy =>
    tupleInt_vanish a ha hvanf j y (le_trans hcaf.le hy)
  have hSng : ∀ j : ℕ, ContDiff ℝ ∞ (tupleInt a j g) := fun j => tupleInt_smooth a j hsmg
  have hSnf : ∀ j : ℕ, ContDiff ℝ ∞ (tupleInt a j f) := fun j => tupleInt_smooth a j hsmf
  have hbg : ∀ m n : ℕ, tupleInt a m (tupleInt a n g) x
      = if m = 0 ∧ n = 0 then g x
        else if (m = 0 ∧ n = 1) ∨ (m = 1 ∧ n = 0) then Rank.J a g x
          else if m = 1 ∧ n = 1 then Rank.J a (Rank.J a g) x else 0 :=
    fun m n => tupleInt_pair_value ha ⟨hsmg, cg, hcag, hvang⟩ m n hx
  have hbf : ∀ m n : ℕ, tupleInt a m (tupleInt a n f) x
      = if m = 0 ∧ n = 0 then f x
        else if (m = 0 ∧ n = 1) ∨ (m = 1 ∧ n = 0) then Rank.J a f x
          else if m = 1 ∧ n = 1 then Rank.J a (Rank.J a f) x else 0 :=
    fun m n => tupleInt_pair_value ha ⟨hsmf, cf, hcaf, hvanf⟩ m n hx
  have hbig : ∀ Mo No : ℕ, 3 ≤ Mo ∨ 3 ≤ No →
      (∑ s ∈ Finset.range (Mo+1), ∑ t ∈ Finset.range (No+1),
        (Mo.choose s : ℝ) * (No.choose t : ℝ) *
          (tupleInt a s (tupleInt a t g) x *
            tupleInt a (Mo - s) (tupleInt a (No - t) f) x)) = 0 := by
    intro Mo No hcase
    refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun t ht => ?_
    have hsle : s ≤ Mo := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have htle : t ≤ No := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rcases hcase with hM | hN
    · rcases le_or_lt 2 s with h2 | h2
      · rw [tupleInt_two_le ha h2 (hSng t) (hVng t) hx, zero_mul, mul_zero]
      · rw [tupleInt_two_le ha (by omega) (hSnf (No - t)) (hVnf (No - t)) hx,
          mul_zero, mul_zero]
    · rcases le_or_lt 2 t with h2 | h2
      · rw [hbg s t, if_neg (by omega), if_neg (by omega), if_neg (by omega),
          zero_mul, mul_zero]
      · rw [hbf (Mo - s) (No - t), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), mul_zero, mul_zero]
  rcases le_or_lt Mn 2 with hM | hM
  · rcases le_or_lt Nn 2 with hN | hN
    · interval_cases Mn <;> interval_cases Nn <;>
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, hbg, hbf,
          pair_power_eval, DiffTrace.rankB, Residue.product] <;>
        norm_num <;> ring
    · rw [pair_power_eval, hbig Mn Nn (Or.inr (by omega))]
      rw [zero_pow (by omega : Nn ≠ 0), zero_pow (by omega : Nn - 1 ≠ 0),
        zero_pow (by omega : Nn - 2 ≠ 0)]
      ring
  · rw [pair_power_eval, hbig Mn Nn (Or.inl (by omega))]
    rw [zero_pow (by omega : Mn ≠ 0), zero_pow (by omega : Mn - 1 ≠ 0),
      zero_pow (by omega : Mn - 2 ≠ 0)]
    ring

/-- A finite double sum comes out of the window integral. -/
theorem integral_double_sum {a : ℝ} (F : ℕ → ℕ → ℝ → ℝ) (Mn Nn : ℕ)
    (hF : ∀ m n, Continuous (F m n)) :
    (∫ x in (0:ℝ)..a, ∑ s ∈ Finset.range (Mn+1), ∑ t ∈ Finset.range (Nn+1), F s t x)
      = ∑ s ∈ Finset.range (Mn+1), ∑ t ∈ Finset.range (Nn+1),
          ∫ x in (0:ℝ)..a, F s t x := by
  classical
  have h1 : ∀ s : ℕ, IntervalIntegrable (fun x => ∑ t ∈ Finset.range (Nn+1), F s t x)
      MeasureTheory.volume 0 a := fun s =>
    (continuous_finset_sum _ fun t _ => hF s t).intervalIntegrable 0 a
  calc (∫ x in (0:ℝ)..a, ∑ s ∈ Finset.range (Mn+1), ∑ t ∈ Finset.range (Nn+1), F s t x)
      = ∑ s ∈ Finset.range (Mn+1), ∫ x in (0:ℝ)..a,
          ∑ t ∈ Finset.range (Nn+1), F s t x :=
        intervalIntegral.integral_finset_sum (fun s _ => h1 s)
    _ = ∑ s ∈ Finset.range (Mn+1), ∑ t ∈ Finset.range (Nn+1),
          ∫ x in (0:ℝ)..a, F s t x :=
        Finset.sum_congr rfl fun s _ =>
          intervalIntegral.integral_finset_sum
            (fun t _ => (hF s t).intervalIntegrable 0 a)

set_option maxHeartbeats 1600000 in
/-- **The test coefficient of (21.5) is the limit value of
`config_limit`.**  Integrating `rank_pair_pointwise` over the window and
taking the finite sums outside the integral, the coefficient of the
product action is the alternating binomial sum of the window integrals of
the blocks of (21.4). -/
theorem config_value {a : ℝ} (ha : 0 < a) {g f : ℝ → ℝ}
    (hg : Rank.Test a g) (hf : Rank.Test a f) (Mn Nn : ℕ) :
    DiffTrace.coeffTest a g f Mn Nn
      = (-1:ℝ)^(Mn+Nn) * ∑ s ∈ Finset.range (Mn+1), ∑ t ∈ Finset.range (Nn+1),
          (Mn.choose s : ℝ) * (Nn.choose t : ℝ) *
            ∫ x in (0:ℝ)..a, tupleInt a s (tupleInt a t g) x *
              tupleInt a (Mn - s) (tupleInt a (Nn - t) f) x := by
  classical
  have hint : ∀ m n : ℕ, Continuous
      (fun x => (Mn.choose m : ℝ) * (Nn.choose n : ℝ) *
        (tupleInt a m (tupleInt a n g) x *
          tupleInt a (Mn - m) (tupleInt a (Nn - n) f) x)) := by
    intro m n
    refine continuous_const.mul ?_
    exact (tupleInt_smooth a m (tupleInt_smooth a n hg.1)).continuous.mul
      (tupleInt_smooth a (Mn - m) (tupleInt_smooth a (Nn - n) hf.1)).continuous
  have h1 : DiffTrace.coeffTest a g f Mn Nn
      = ∫ x in (0:ℝ)..a, (-1:ℝ)^(Mn+Nn) * ∑ s ∈ Finset.range (Mn+1),
          ∑ t ∈ Finset.range (Nn+1), (Mn.choose s : ℝ) * (Nn.choose t : ℝ) *
            (tupleInt a s (tupleInt a t g) x *
              tupleInt a (Mn - s) (tupleInt a (Nn - t) f) x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    refine rank_pair_pointwise ha hg hf Mn Nn ?_
    rw [Set.uIcc_of_le ha.le] at hx
    exact hx.1
  rw [h1, intervalIntegral.integral_const_mul,
    integral_double_sum (fun s t x => (Mn.choose s : ℝ) * (Nn.choose t : ℝ) *
      (tupleInt a s (tupleInt a t g) x *
        tupleInt a (Mn - s) (tupleInt a (Nn - t) f) x)) Mn Nn hint]
  refine congrArg (fun z => (-1:ℝ)^(Mn+Nn) * z) ?_
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
    intervalIntegral.integral_const_mul _ _


/-- Disjoint supports are exactly the pure pairs. -/
theorem pure_of_disjoint {m n : ℕ} {c : Fin m → B.Place} {e : Fin n → B.Place}
    (hdisj : Disjoint (support B c) (support B e)) :
    ∀ j ∈ jointSupport B c e, multi c j = 0 ∨ multi e j = 0 := by
  classical
  intro j _
  by_cases hc : j ∈ support B c
  · right
    by_contra hcon
    exact (Finset.disjoint_left.mp hdisj hc) (by simpa [mem_support, mult_eq_multi] using hcon)
  · left
    by_contra hcon
    exact hc (by simpa [mem_support, mult_eq_multi] using hcon)

/-- **The main configurations of a pure pair of (21.5).**  For a pair
whose supports are disjoint, the configurations with no shared prime that
cover the joint support factor into the two pure products against the
double subset sum of `config_sum_split`: the shifts of a disjoint union
add. -/
theorem main_config_value {m n : ℕ} (c : Fin m → B.Place) (e : Fin n → B.Place)
    (hdisj : Disjoint (support B c) (support B e)) (Φ : ℝ → ℝ → ℝ) :
    (∑ q ∈ ((jointSupport B c e).powerset ×ˢ (jointSupport B c e).powerset).filter
        (fun q => ¬ (∃ j ∈ jointSupport B c e, j ∈ q.1 ∧ j ∈ q.2) ∧
          jointSupport B c e ⊆ q.1 ∪ q.2),
      (∏ j ∈ jointSupport B c e, blockVal (coordLog B.J j.val) (B.p j)
          (multi c j) (multi e j) (decide (j ∈ q.1)) (decide (j ∈ q.2))) *
        Φ (∑ j ∈ q.1, coordLog B.J j.val) (∑ j ∈ q.2, coordLog B.J j.val))
      = pureProd B c * pureProd B e *
        (∑ T₁ ∈ (support B c).powerset, ∑ T₂ ∈ (support B e).powerset,
          Φ ((∑ j ∈ T₁, coordLog B.J j.val) + ∑ j ∈ T₂, coordLog B.J j.val)
            ((∑ j ∈ support B c \ T₁, coordLog B.J j.val)
              + ∑ j ∈ support B e \ T₂, coordLog B.J j.val)) := by
  classical
  have hpure := pure_of_disjoint B hdisj
  have hS := jointSupport_mult B c e
  rw [pair_main_value B (multi c) (multi e) (jointSupport B c e) hS hpure
      (fun Tu Tv => Φ (∑ j ∈ Tu, coordLog B.J j.val) (∑ j ∈ Tv, coordLog B.J j.val)),
    main_pairs_reindex B (jointSupport B c e)
      (fun Tu Tv => Φ (∑ j ∈ Tu, coordLog B.J j.val) (∑ j ∈ Tv, coordLog B.J j.val)),
    pair_main_factored B c e hpure
      (fun Tu Tv => Φ (∑ j ∈ Tu, coordLog B.J j.val) (∑ j ∈ Tv, coordLog B.J j.val))]
  refine congrArg (fun z => pureProd B c * pureProd B e * z) ?_
  refine Finset.sum_congr rfl fun T₁ hT₁ => Finset.sum_congr rfl fun T₂ hT₂ => ?_
  have h1 : Disjoint T₁ T₂ :=
    hdisj.mono (Finset.mem_powerset.mp hT₁) (Finset.mem_powerset.mp hT₂)
  have h2 : Disjoint (support B c \ T₁) (support B e \ T₂) :=
    hdisj.mono Finset.sdiff_subset Finset.sdiff_subset
  show Φ (∑ j ∈ T₁ ∪ T₂, coordLog B.J j.val)
      (∑ j ∈ (support B c \ T₁) ∪ (support B e \ T₂), coordLog B.J j.val) = _
  rw [Finset.sum_union h1, Finset.sum_union h2]

/-- A pair whose supports meet carries a prime charged on both sides. -/
theorem cross_of_not_disjoint {m n : ℕ} {c : Fin m → B.Place} {e : Fin n → B.Place}
    (hnd : ¬ Disjoint (support B c) (support B e)) :
    ¬ ∀ j ∈ jointSupport B c e, multi c j = 0 ∨ multi e j = 0 := by
  classical
  obtain ⟨j, hjc, hje⟩ := Finset.not_disjoint_iff.mp hnd
  intro hall
  have hj : j ∈ jointSupport B c e := Finset.mem_union_left _ hjc
  have hc : multi c j ≠ 0 := by
    have := (mem_support B c j).mp hjc
    simpa [mult_eq_multi] using this
  have he : multi e j ≠ 0 := by
    have := (mem_support B e j).mp hje
    simpa [mult_eq_multi] using this
  rcases hall j hj with h | h
  · exact hc h
  · exact he h

/-- **The regrouping of (21.5).**  The exact inner sum of `mixed_exact`
is the gated sum of configurations of `config_sum_split`, minus the pairs
whose supports meet, plus the configurations with a shared prime, minus
the correction. -/
theorem mixed_regroup {m n : ℕ} (Φ : ℝ → ℝ → ℝ)
    (Ψ : Finset B.Place → ℝ → ℝ → ℝ) :
    (∑ c : Fin m → B.Place, ∑ e : Fin n → B.Place,
      ∑ Tu ∈ (jointSupport B c e).powerset, ∑ Tv ∈ (jointSupport B c e).powerset,
        (∏ j ∈ jointSupport B c e, blockVal (coordLog B.J j.val) (B.p j)
            (multi c j) (multi e j) (decide (j ∈ Tu)) (decide (j ∈ Tv))) *
          (Φ (∑ j ∈ Tu, coordLog B.J j.val) (∑ j ∈ Tv, coordLog B.J j.val)
            - Ψ (jointSupport B c e) (∑ j ∈ Tu, coordLog B.J j.val)
                (∑ j ∈ Tv, coordLog B.J j.val)))
      = ((∑ c : Fin m → B.Place, ∑ e : Fin n → B.Place,
            pureProd B c * pureProd B e *
              (∑ T₁ ∈ (support B c).powerset, ∑ T₂ ∈ (support B e).powerset,
                Φ ((∑ j ∈ T₁, coordLog B.J j.val) + ∑ j ∈ T₂, coordLog B.J j.val)
                  ((∑ j ∈ support B c \ T₁, coordLog B.J j.val)
                    + ∑ j ∈ support B e \ T₂, coordLog B.J j.val)))
          - ∑ c : Fin m → B.Place,
              ∑ e ∈ (univ : Finset (Fin n → B.Place)).filter
                (fun e => ¬ Disjoint (support B c) (support B e)),
                pureProd B c * pureProd B e *
                  (∑ T₁ ∈ (support B c).powerset, ∑ T₂ ∈ (support B e).powerset,
                    Φ ((∑ j ∈ T₁, coordLog B.J j.val) + ∑ j ∈ T₂, coordLog B.J j.val)
                      ((∑ j ∈ support B c \ T₁, coordLog B.J j.val)
                        + ∑ j ∈ support B e \ T₂, coordLog B.J j.val)))
        + (∑ c : Fin m → B.Place, ∑ e : Fin n → B.Place,
            ∑ q ∈ ((jointSupport B c e).powerset ×ˢ
                (jointSupport B c e).powerset).filter
                  (fun q => ∃ j ∈ jointSupport B c e, j ∈ q.1 ∧ j ∈ q.2),
              (∏ j ∈ jointSupport B c e, blockVal (coordLog B.J j.val) (B.p j)
                  (multi c j) (multi e j) (decide (j ∈ q.1)) (decide (j ∈ q.2))) *
                Φ (∑ j ∈ q.1, coordLog B.J j.val) (∑ j ∈ q.2, coordLog B.J j.val))
        - ∑ c : Fin m → B.Place, ∑ e : Fin n → B.Place,
            ∑ q ∈ (jointSupport B c e).powerset ×ˢ (jointSupport B c e).powerset,
              (∏ j ∈ jointSupport B c e, blockVal (coordLog B.J j.val) (B.p j)
                  (multi c j) (multi e j) (decide (j ∈ q.1)) (decide (j ∈ q.2))) *
                Ψ (jointSupport B c e) (∑ j ∈ q.1, coordLog B.J j.val)
                  (∑ j ∈ q.2, coordLog B.J j.val) := by
  classical
  -- the inner difference splits, the correction becoming a sum over pairs
  have e1 : ∀ (c : Fin m → B.Place) (e : Fin n → B.Place),
      (∑ Tu ∈ (jointSupport B c e).powerset,
        ∑ Tv ∈ (jointSupport B c e).powerset,
          (∏ j ∈ jointSupport B c e, blockVal (coordLog B.J j.val) (B.p j)
              (multi c j) (multi e j) (decide (j ∈ Tu)) (decide (j ∈ Tv))) *
            (Φ (∑ j ∈ Tu, coordLog B.J j.val) (∑ j ∈ Tv, coordLog B.J j.val)
              - Ψ (jointSupport B c e) (∑ j ∈ Tu, coordLog B.J j.val)
                  (∑ j ∈ Tv, coordLog B.J j.val)))
        = (∑ Tu ∈ (jointSupport B c e).powerset,
            ∑ Tv ∈ (jointSupport B c e).powerset,
              (∏ j ∈ jointSupport B c e, blockVal (coordLog B.J j.val) (B.p j)
                  (multi c j) (multi e j) (decide (j ∈ Tu)) (decide (j ∈ Tv))) *
                Φ (∑ j ∈ Tu, coordLog B.J j.val) (∑ j ∈ Tv, coordLog B.J j.val))
          - ∑ q ∈ (jointSupport B c e).powerset ×ˢ (jointSupport B c e).powerset,
              (∏ j ∈ jointSupport B c e, blockVal (coordLog B.J j.val) (B.p j)
                  (multi c j) (multi e j) (decide (j ∈ q.1)) (decide (j ∈ q.2))) *
                Ψ (jointSupport B c e) (∑ j ∈ q.1, coordLog B.J j.val)
                  (∑ j ∈ q.2, coordLog B.J j.val) := by
    intro c e
    rw [Finset.sum_product' (jointSupport B c e).powerset (jointSupport B c e).powerset
      (fun Tu Tv => (∏ j ∈ jointSupport B c e, blockVal (coordLog B.J j.val) (B.p j)
          (multi c j) (multi e j) (decide (j ∈ Tu)) (decide (j ∈ Tv))) *
        Ψ (jointSupport B c e) (∑ j ∈ Tu, coordLog B.J j.val)
          (∑ j ∈ Tv, coordLog B.J j.val))]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun Tu _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun Tv _ => by ring
  -- the configurations split into the main ones and those with a shared prime
  have e2 : ∀ (c : Fin m → B.Place) (e : Fin n → B.Place),
      (∑ Tu ∈ (jointSupport B c e).powerset,
        ∑ Tv ∈ (jointSupport B c e).powerset,
          (∏ j ∈ jointSupport B c e, blockVal (coordLog B.J j.val) (B.p j)
              (multi c j) (multi e j) (decide (j ∈ Tu)) (decide (j ∈ Tv))) *
            Φ (∑ j ∈ Tu, coordLog B.J j.val) (∑ j ∈ Tv, coordLog B.J j.val))
        = (∑ q ∈ ((jointSupport B c e).powerset ×ˢ
              (jointSupport B c e).powerset).filter
                (fun q => ¬ (∃ j ∈ jointSupport B c e, j ∈ q.1 ∧ j ∈ q.2) ∧
                  jointSupport B c e ⊆ q.1 ∪ q.2),
            (∏ j ∈ jointSupport B c e, blockVal (coordLog B.J j.val) (B.p j)
                (multi c j) (multi e j) (decide (j ∈ q.1)) (decide (j ∈ q.2))) *
              Φ (∑ j ∈ q.1, coordLog B.J j.val) (∑ j ∈ q.2, coordLog B.J j.val))
          + ∑ q ∈ ((jointSupport B c e).powerset ×ˢ
              (jointSupport B c e).powerset).filter
                (fun q => ∃ j ∈ jointSupport B c e, j ∈ q.1 ∧ j ∈ q.2),
              (∏ j ∈ jointSupport B c e, blockVal (coordLog B.J j.val) (B.p j)
                  (multi c j) (multi e j) (decide (j ∈ q.1)) (decide (j ∈ q.2))) *
                Φ (∑ j ∈ q.1, coordLog B.J j.val) (∑ j ∈ q.2, coordLog B.J j.val) :=
    fun c e => pair_inner_split B (multi c) (multi e) (jointSupport B c e)
      (jointSupport_mult B c e)
      (fun Tu Tv => Φ (∑ j ∈ Tu, coordLog B.J j.val) (∑ j ∈ Tv, coordLog B.J j.val))
  -- the main configurations: a pure pair factors, a crossing pair gives nothing
  have e3 : ∀ c : Fin m → B.Place,
      (∑ e : Fin n → B.Place,
        ∑ q ∈ ((jointSupport B c e).powerset ×ˢ
            (jointSupport B c e).powerset).filter
              (fun q => ¬ (∃ j ∈ jointSupport B c e, j ∈ q.1 ∧ j ∈ q.2) ∧
                jointSupport B c e ⊆ q.1 ∪ q.2),
          (∏ j ∈ jointSupport B c e, blockVal (coordLog B.J j.val) (B.p j)
              (multi c j) (multi e j) (decide (j ∈ q.1)) (decide (j ∈ q.2))) *
            Φ (∑ j ∈ q.1, coordLog B.J j.val) (∑ j ∈ q.2, coordLog B.J j.val))
        = (∑ e : Fin n → B.Place, pureProd B c * pureProd B e *
            (∑ T₁ ∈ (support B c).powerset, ∑ T₂ ∈ (support B e).powerset,
              Φ ((∑ j ∈ T₁, coordLog B.J j.val) + ∑ j ∈ T₂, coordLog B.J j.val)
                ((∑ j ∈ support B c \ T₁, coordLog B.J j.val)
                  + ∑ j ∈ support B e \ T₂, coordLog B.J j.val)))
          - ∑ e ∈ (univ : Finset (Fin n → B.Place)).filter
              (fun e => ¬ Disjoint (support B c) (support B e)),
              pureProd B c * pureProd B e *
                (∑ T₁ ∈ (support B c).powerset, ∑ T₂ ∈ (support B e).powerset,
                  Φ ((∑ j ∈ T₁, coordLog B.J j.val) + ∑ j ∈ T₂, coordLog B.J j.val)
                    ((∑ j ∈ support B c \ T₁, coordLog B.J j.val)
                      + ∑ j ∈ support B e \ T₂, coordLog B.J j.val)) := by
    intro c
    rw [eq_sub_iff_add_eq,
      ← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin n → B.Place))
        (fun e => ¬ Disjoint (support B c) (support B e))
        (fun e => pureProd B c * pureProd B e *
          (∑ T₁ ∈ (support B c).powerset, ∑ T₂ ∈ (support B e).powerset,
            Φ ((∑ j ∈ T₁, coordLog B.J j.val) + ∑ j ∈ T₂, coordLog B.J j.val)
              ((∑ j ∈ support B c \ T₁, coordLog B.J j.val)
                + ∑ j ∈ support B e \ T₂, coordLog B.J j.val))),
      ← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin n → B.Place))
        (fun e => ¬ Disjoint (support B c) (support B e))
        (fun e => ∑ q ∈ ((jointSupport B c e).powerset ×ˢ
            (jointSupport B c e).powerset).filter
              (fun q => ¬ (∃ j ∈ jointSupport B c e, j ∈ q.1 ∧ j ∈ q.2) ∧
                jointSupport B c e ⊆ q.1 ∪ q.2),
          (∏ j ∈ jointSupport B c e, blockVal (coordLog B.J j.val) (B.p j)
              (multi c j) (multi e j) (decide (j ∈ q.1)) (decide (j ∈ q.2))) *
            Φ (∑ j ∈ q.1, coordLog B.J j.val) (∑ j ∈ q.2, coordLog B.J j.val))]
    have hz : (∑ e ∈ (univ : Finset (Fin n → B.Place)).filter
        (fun e => ¬ Disjoint (support B c) (support B e)),
        ∑ q ∈ ((jointSupport B c e).powerset ×ˢ
            (jointSupport B c e).powerset).filter
              (fun q => ¬ (∃ j ∈ jointSupport B c e, j ∈ q.1 ∧ j ∈ q.2) ∧
                jointSupport B c e ⊆ q.1 ∪ q.2),
          (∏ j ∈ jointSupport B c e, blockVal (coordLog B.J j.val) (B.p j)
              (multi c j) (multi e j) (decide (j ∈ q.1)) (decide (j ∈ q.2))) *
            Φ (∑ j ∈ q.1, coordLog B.J j.val) (∑ j ∈ q.2, coordLog B.J j.val)) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      exact pair_main_cross_zero B (multi c) (multi e) (jointSupport B c e)
        (cross_of_not_disjoint B (Finset.mem_filter.mp he).2)
        (fun Tu Tv => Φ (∑ j ∈ Tu, coordLog B.J j.val) (∑ j ∈ Tv, coordLog B.J j.val))
    have hd2 : (∑ e ∈ (univ : Finset (Fin n → B.Place)).filter
        (fun e => ¬ ¬ Disjoint (support B c) (support B e)),
        ∑ q ∈ ((jointSupport B c e).powerset ×ˢ
            (jointSupport B c e).powerset).filter
              (fun q => ¬ (∃ j ∈ jointSupport B c e, j ∈ q.1 ∧ j ∈ q.2) ∧
                jointSupport B c e ⊆ q.1 ∪ q.2),
          (∏ j ∈ jointSupport B c e, blockVal (coordLog B.J j.val) (B.p j)
              (multi c j) (multi e j) (decide (j ∈ q.1)) (decide (j ∈ q.2))) *
            Φ (∑ j ∈ q.1, coordLog B.J j.val) (∑ j ∈ q.2, coordLog B.J j.val))
        = ∑ e ∈ (univ : Finset (Fin n → B.Place)).filter
            (fun e => ¬ ¬ Disjoint (support B c) (support B e)),
            pureProd B c * pureProd B e *
              (∑ T₁ ∈ (support B c).powerset, ∑ T₂ ∈ (support B e).powerset,
                Φ ((∑ j ∈ T₁, coordLog B.J j.val) + ∑ j ∈ T₂, coordLog B.J j.val)
                  ((∑ j ∈ support B c \ T₁, coordLog B.J j.val)
                    + ∑ j ∈ support B e \ T₂, coordLog B.J j.val)) := by
      refine Finset.sum_congr rfl fun e he => ?_
      exact main_config_value B c e (not_not.mp (Finset.mem_filter.mp he).2) Φ
    rw [hz, hd2, zero_add]
    ring
  -- assemble
  calc (∑ c : Fin m → B.Place, ∑ e : Fin n → B.Place,
        ∑ Tu ∈ (jointSupport B c e).powerset, ∑ Tv ∈ (jointSupport B c e).powerset,
          (∏ j ∈ jointSupport B c e, blockVal (coordLog B.J j.val) (B.p j)
              (multi c j) (multi e j) (decide (j ∈ Tu)) (decide (j ∈ Tv))) *
            (Φ (∑ j ∈ Tu, coordLog B.J j.val) (∑ j ∈ Tv, coordLog B.J j.val)
              - Ψ (jointSupport B c e) (∑ j ∈ Tu, coordLog B.J j.val)
                  (∑ j ∈ Tv, coordLog B.J j.val)))
      = ∑ c : Fin m → B.Place, ∑ e : Fin n → B.Place,
          (((∑ q ∈ ((jointSupport B c e).powerset ×ˢ
                (jointSupport B c e).powerset).filter
                  (fun q => ¬ (∃ j ∈ jointSupport B c e, j ∈ q.1 ∧ j ∈ q.2) ∧
                    jointSupport B c e ⊆ q.1 ∪ q.2),
              (∏ j ∈ jointSupport B c e, blockVal (coordLog B.J j.val) (B.p j)
                  (multi c j) (multi e j) (decide (j ∈ q.1)) (decide (j ∈ q.2))) *
                Φ (∑ j ∈ q.1, coordLog B.J j.val) (∑ j ∈ q.2, coordLog B.J j.val))
            + ∑ q ∈ ((jointSupport B c e).powerset ×ˢ
                (jointSupport B c e).powerset).filter
                  (fun q => ∃ j ∈ jointSupport B c e, j ∈ q.1 ∧ j ∈ q.2),
                (∏ j ∈ jointSupport B c e, blockVal (coordLog B.J j.val) (B.p j)
                    (multi c j) (multi e j) (decide (j ∈ q.1)) (decide (j ∈ q.2))) *
                  Φ (∑ j ∈ q.1, coordLog B.J j.val) (∑ j ∈ q.2, coordLog B.J j.val))
            - ∑ q ∈ (jointSupport B c e).powerset ×ˢ (jointSupport B c e).powerset,
                (∏ j ∈ jointSupport B c e, blockVal (coordLog B.J j.val) (B.p j)
                    (multi c j) (multi e j) (decide (j ∈ q.1)) (decide (j ∈ q.2))) *
                  Ψ (jointSupport B c e) (∑ j ∈ q.1, coordLog B.J j.val)
                    (∑ j ∈ q.2, coordLog B.J j.val)) := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
        rw [e1 c e, e2 c e]
    _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [Finset.sum_congr rfl (fun c (_ : c ∈ (univ : Finset (Fin m → B.Place))) =>
          e3 c), Finset.sum_sub_distrib]

variable (J : ℕ → Instance) (P : Finset ℕ) {a δ M : ℝ}
    (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hd : 0 ≤ δ) (hm : 0 < M) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)

include E hd hm hw hq in
/-- The sums that dominate the repeated places tend to zero. -/
theorem rest_dominating_tendsto (ha : 0 < a) (s n : ℕ) :
    Tendsto (fun k => ∑ t ∈ (univ : Finset (Fin s → (boxAt (J k) P a).Place)).filter
        (fun t => ¬ Function.Injective t),
        (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0),
          (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
            ((∏ r, coordLog (J k) (t r).val ^ c r / ((boxAt (J k) P a).p (t r) - 1)) * 1)))
      atTop (𝓝 0) :=
  non_injective_group_tendsto J P E hd hm hw hq ha (G := 1) zero_le_one s n
    (fun _ _ => 1) (fun _ _ => by norm_num)

include E hd hm hw hq in
/-- At one support size the nested prime sums of (21.5) approach their
iterated integrals uniformly in the base point. -/
theorem size_nested_uniform (ha : 0 < a) {g : ℝ → ℝ} (hg : Rank.Test a g) (s n : ℕ)
    (b : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ Set.Icc (0:ℝ) b,
      |(∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0),
          (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
            nestedPrime (boxAt (J k) P a) (List.ofFn (fun r => c r - 1)) g x)
        - ∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0),
          (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
            nestedInt a (List.ofFn (fun r => c r - 1)) g x| ≤ ε := by
  classical
  set Cs : ℝ := ∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter
      (fun c => ∀ r, c r ≠ 0), (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) with hCs
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun c _ => Nat.cast_nonneg _
  have hpos : 0 < ε / (Cs + 1) := by positivity
  have h : ∀ᶠ k in atTop, ∀ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter
      (fun c => ∀ r, c r ≠ 0), ∀ x ∈ Set.Icc (0:ℝ) b,
      |nestedPrime (boxAt (J k) P a) (List.ofFn (fun r => c r - 1)) g x
        - nestedInt a (List.ofFn (fun r => c r - 1)) g x| ≤ ε/(Cs+1) :=
    (eventually_all_finset _).mpr fun c _ =>
      nested_prime_limit J P E hd hm hw hq ha (List.ofFn fun r => c r - 1) g hg.1 b
        (ε/(Cs+1)) hpos
  filter_upwards [h] with k hk x hx
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter
      (fun c => ∀ r, c r ≠ 0),
      |(Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
          nestedPrime (boxAt (J k) P a) (List.ofFn (fun r => c r - 1)) g x
        - (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
          nestedInt a (List.ofFn (fun r => c r - 1)) g x|
      ≤ (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) * (ε/(Cs+1)) := by
    intro c hc
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hk c hc x hx) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← hCs, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [hε.le, hCs0]

include E hd hm hw hq in
/-- At one support size the tuples with a repeated place are uniformly
small. -/
theorem size_rest_uniform (ha : 0 < a) {g : ℝ → ℝ} (hg : Rank.Test a g) (s n : ℕ)
    (b : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ Set.Icc (0:ℝ) b,
      |∑ t ∈ (univ : Finset (Fin s → (boxAt (J k) P a).Place)).filter
          (fun t => ¬ Function.Injective t),
          (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0),
            (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
              ((∏ r, coordLog (J k) (t r).val ^ c r / ((boxAt (J k) P a).p (t r) - 1)) *
                g ((∑ r, coordLog (J k) (t r).val) + x)))| ≤ ε := by
  classical
  obtain ⟨G, hG0, hG⟩ := test_bound hg
  have hpos : (0:ℝ) < ε/(G+1) := by positivity
  filter_upwards [Filter.Tendsto.eventually_le_const hpos
    (rest_dominating_tendsto J P E hd hm hw hq ha s n)] with k hk x hx
  refine (non_inj_abs_le (boxAt (J k) P a) s n hG0 hG hx.1).trans ?_
  refine (mul_le_mul_of_nonneg_left hk hG0).trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [hε.le, hG0]

include E hd hm hw hq in
/-- One index of (21.5) converges to its iterated integrals uniformly on
a window of the base point. -/
theorem tuple_uniform (ha : 0 < a) {g : ℝ → ℝ} (hg : Rank.Test a g) (n : ℕ) (b : ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ Set.Icc (0:ℝ) b,
      |tupleFun (boxAt (J k) P a) n g x - tupleInt a n g x| ≤ ε := by
  classical
  have hε1 : (0:ℝ) < ε / (2 * (n+1)) := by positivity
  have hnest : ∀ᶠ k in atTop, ∀ s ∈ Finset.range (n+1), ∀ x ∈ Set.Icc (0:ℝ) b,
      |(∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0),
          (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
            nestedPrime (boxAt (J k) P a) (List.ofFn (fun r => c r - 1)) g x)
        - ∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0),
          (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
            nestedInt a (List.ofFn (fun r => c r - 1)) g x| ≤ ε / (2 * (n+1)) :=
    (eventually_all_finset _).mpr fun s _ =>
      size_nested_uniform J P E hd hm hw hq ha hg s n b _ hε1
  have hrest : ∀ᶠ k in atTop, ∀ s ∈ Finset.range (n+1), ∀ x ∈ Set.Icc (0:ℝ) b,
      |∑ t ∈ (univ : Finset (Fin s → (boxAt (J k) P a).Place)).filter
          (fun t => ¬ Function.Injective t),
          (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0),
            (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
              ((∏ r, coordLog (J k) (t r).val ^ c r / ((boxAt (J k) P a).p (t r) - 1)) *
                g ((∑ r, coordLog (J k) (t r).val) + x)))| ≤ ε / (2 * (n+1)) :=
    (eventually_all_finset _).mpr fun s _ =>
      size_rest_uniform J P E hd hm hw hq ha hg s n b _ hε1
  filter_upwards [hnest, hrest] with k hk1 hk2 x hx
  rw [tuple_nested, tupleInt, ← mul_sub, abs_mul,
    show |(-1:ℝ)^n| = 1 from by rw [abs_pow, abs_neg, abs_one, one_pow], one_mul,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hbound : ∀ s ∈ Finset.range (n+1),
      |((-1:ℝ)^s / (s.factorial : ℝ)) *
          ((∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0),
              (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
                nestedPrime (boxAt (J k) P a) (List.ofFn (fun r => c r - 1)) g x)
            - ∑ t ∈ (univ : Finset (Fin s → (boxAt (J k) P a).Place)).filter
                (fun t => ¬ Function.Injective t),
              (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter
                  (fun c => ∀ r, c r ≠ 0),
                (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
                  ((∏ r, coordLog (J k) (t r).val ^ c r / ((boxAt (J k) P a).p (t r) - 1)) *
                    g ((∑ r, coordLog (J k) (t r).val) + x))))
        - ((-1:ℝ)^s / (s.factorial : ℝ)) *
          ∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0),
            (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
              nestedInt a (List.ofFn (fun r => c r - 1)) g x|
      ≤ 2 * (ε / (2 * (n+1))) := by
    intro s hs
    have hA : |((-1:ℝ)^s / (s.factorial : ℝ))| ≤ 1 := by
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast, div_le_one (by positivity)]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero s)
    exact size_diff_bound hA (hk1 s hs x hx) (hk2 s hs x hx)
  refine (Finset.sum_le_sum hbound).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  refine le_of_eq ?_
  have hne : ((n:ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

include E hd hm hw hq in
/-- The object of (21.4) is eventually bounded by a constant times the
supremum of its function, uniformly in the function and in the base
point.  This is what lets the inner object of one index of (21.5) be
replaced by its limit. -/
theorem tuple_abs_le (ha : 0 < a) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ (F : ℝ → ℝ) (G : ℝ), 0 ≤ G →
      (∀ y, 0 ≤ y → |F y| ≤ G) → ∀ x : ℝ, 0 ≤ x →
        |tupleFun (boxAt (J k) P a) n F x| ≤ C * G := by
  classical
  have hWnn : (0:ℝ) ≤ (a^n+1)*(a+1) :=
    mul_nonneg (by nlinarith [pow_nonneg ha.le n]) (by linarith [ha.le])
  refine ⟨∑ s ∈ Finset.range (n+1), (1/(s.factorial:ℝ)) *
      (2 * ((∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), (Nat.multinomial (univ : Finset (Fin s)) c : ℝ)) * ((a^n+1)*(a+1))^s)), ?_, ?_⟩
  · refine Finset.sum_nonneg fun s _ => ?_
    have hAs : (0:ℝ) ≤ ∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0), (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) :=
      Finset.sum_nonneg fun c _ => by positivity
    exact mul_nonneg (by positivity)
      (mul_nonneg (by norm_num) (mul_nonneg hAs (pow_nonneg hWnn s)))
  · have hlev : ∀ᶠ k in atTop, ∀ m ∈ Finset.range (n+1),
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
    intro F G hG0 hFG x hx
    rw [tuple_nested, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [abs_mul]
    have hfac : |(-1:ℝ)^s / (s.factorial:ℝ)| = 1/(s.factorial:ℝ) := by
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
    rw [hfac, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact tuple_size_abs_le (boxAt (J k) P a) hWnn hG0 hFG hx s n
      (fun m hmn => hklev m (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)))

include E hp hd hm hw hq in
/-- The evaluation of the shifted product of two test functions is
bounded, uniformly in the shifts and in the instance: the mass of the
common measure is bounded and each test function is bounded on the
half-line. -/
theorem shift_eval_bound (ha : 0 < a) {g f : ℝ → ℝ} (hg : Rank.Test a g)
    (hf : Rank.Test a f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      |(commonAtoms (boxAt (J k) P a)).eval
        (fun x => g (u + x) * f (v + x))| ≤ C := by
  obtain ⟨G, hG0, hG⟩ := test_bound hg
  obtain ⟨F, hF0, hF⟩ := test_bound hf
  have hreg := common_regular J P a E hp hd hm hw hq
  have ha1 : (0:ℝ) ≤ a + 1 := by linarith [ha.le]
  refine ⟨(a+1)*(G*F), mul_nonneg ha1 (mul_nonneg hG0 hF0), ?_⟩
  filter_upwards [hreg.mass ha] with k hmass
  intro u v hu hv
  refine eval_abs_le (hreg.1 k) hmass (mul_nonneg hG0 hF0) ?_
  intro t ht
  rw [abs_mul]
  exact mul_le_mul (hG _ (by linarith [ht.1])) (hF _ (by linarith [ht.1]))
    (abs_nonneg _) hG0

include E hd hm hw hq in
/-- **The pairs of tuples that share a place vanish in the limit.**  By
`share_pair_le` their weight is the square of the share of one place,
summed over the places, times a constant; that sum tends to zero by
`share_pow_tendsto`, the shared place carrying one inverse factor from
each half of the pair.  This is what lets the gate of `config_sum_split`
be removed. -/
theorem share_pair_tendsto (ha : 0 < a) (m₁ m₂ : ℕ) :
    Tendsto (fun k => ∑ c₁ : Fin m₁ → (boxAt (J k) P a).Place,
      ∑ c₂ ∈ (univ : Finset (Fin m₂ → (boxAt (J k) P a).Place)).filter
        (fun c₂ => ¬ Disjoint (support (boxAt (J k) P a) c₁)
          (support (boxAt (J k) P a) c₂)),
        |pureProd (boxAt (J k) P a) c₁| * |pureProd (boxAt (J k) P a) c₂|)
      atTop (𝓝 0) := by
  classical
  set N := max m₁ m₂ with hN
  set W : ℝ := (a^N+1)*(a+1) with hW
  have hWnn : (0:ℝ) ≤ W := by
    rw [hW]
    exact mul_nonneg (by nlinarith [pow_nonneg ha.le N]) (by linarith [ha.le])
  set K : ℝ := placeWeightConst a W m₁ * placeWeightConst a W m₂ with hK
  have hlev : ∀ᶠ k in atTop, ∀ m ∈ Finset.range (N+1),
      (∑ j : (boxAt (J k) P a).Place,
        coordLog (J k) j.val ^ (m+1) / ((boxAt (J k) P a).p j - 1)) ≤ W := by
    refine (Filter.eventually_all_finset _).mpr fun m hmem => ?_
    filter_upwards [prime_weight_bound J P E hd hm hw hq ha m] with k hk
    refine hk.trans ?_
    have hmn : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)
    have h3 : (0:ℝ) ≤ a^N := pow_nonneg ha.le N
    have hpow : a^m ≤ a^N + 1 := by
      rcases le_or_lt 1 a with h1 | h1
      · have := pow_le_pow_right₀ h1 hmn
        linarith
      · have h2 : a^m ≤ 1 := pow_le_one₀ ha.le h1.le
        linarith
    rw [hW]
    exact mul_le_mul_of_nonneg_right hpow (by linarith [ha.le])
  have hzero : Tendsto (fun k => (∑ j : (boxAt (J k) P a).Place,
      (coordLog (J k) j.val / ((boxAt (J k) P a).p j - 1))^2) * K) atTop (𝓝 0) := by
    have h := (share_pow_tendsto J P E hd hm hw hq ha (n := 2) (by norm_num)).mul_const K
    rw [zero_mul] at h
    refine h.congr fun k => ?_
    have hsum : (∑ j : (boxAt (J k) P a).Place,
        coordLog (J k) j.val ^ 2 / ((boxAt (J k) P a).p j - 1) *
          (1/((boxAt (J k) P a).p j - 1)))
        = ∑ j : (boxAt (J k) P a).Place,
          (coordLog (J k) j.val / ((boxAt (J k) P a).p j - 1))^2 :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
  refine squeeze_zero' (Filter.Eventually.of_forall fun k => ?_) ?_ hzero
  · exact Finset.sum_nonneg fun c₁ _ => Finset.sum_nonneg fun c₂ _ => by positivity
  · filter_upwards [hlev] with k hk
    exact share_pair_le (boxAt (J k) P a) hWnn ha.le m₁ m₂
      (fun m hmn => hk m (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)))
      (fun j => coordLog_le (J k) P a j)

include E hd hm hw hq in
/-- **One index of (21.5) converges, uniformly in the base point.**  The
limit is the object of (21.4) at the order of the `s`-derivatives applied
to the object at the order of the `t`-derivatives: the two factors of the
manuscript, each with its own levels.  The inner object is replaced by
its limit at a cost bounded by `tuple_abs_le` times the uniform error of
`tuple_uniform`, which needs the window only up to the support of the
test function, since beyond it both objects vanish; the outer object is
then `tuple_uniform` again, for the limit function, a test function on
the same window by `tupleInt_test`. -/
theorem side_uniform (ha : 0 < a) {g : ℝ → ℝ} (hg : Rank.Test a g)
    (Ms Ns : ℕ) (b : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ Set.Icc (0:ℝ) b,
      |sideFun (boxAt (J k) P a) Ms Ns g x
        - tupleInt a Ms (tupleInt a Ns g) x| ≤ ε := by
  classical
  obtain ⟨hsm, c, hca, hvan⟩ := hg
  obtain ⟨C, hC0, hCk⟩ := tuple_abs_le J P E hd hm hw hq ha Ms
  have hden : (0:ℝ) < 2*(C+1) := by linarith
  have hε' : 0 < ε/(2*(C+1)) := by positivity
  have h1 := tuple_uniform J P E hd hm hw hq ha ⟨hsm, c, hca, hvan⟩ Ns (max b c)
    (ε/(2*(C+1))) hε'
  have h2 := tuple_uniform J P E hd hm hw hq ha
    (tupleInt_test a ha ⟨hsm, c, hca, hvan⟩ Ns) Ms b (ε/2) (by positivity)
  filter_upwards [hCk, h1, h2] with k hk hk1 hk2
  intro x hx
  rw [side_eq_tuple_base (boxAt (J k) P a) Ms Ns g x]
  have hsplit : tupleFun (boxAt (J k) P a) Ms
          (tupleFun (boxAt (J k) P a) Ns g) x
        - tupleInt a Ms (tupleInt a Ns g) x
      = tupleFun (boxAt (J k) P a) Ms
          (fun y => tupleFun (boxAt (J k) P a) Ns g y - tupleInt a Ns g y) x
        + (tupleFun (boxAt (J k) P a) Ms (tupleInt a Ns g) x
            - tupleInt a Ms (tupleInt a Ns g) x) := by
    rw [tupleFun_sub]
    ring
  rw [hsplit]
  refine (abs_add _ _).trans ?_
  have hA : |tupleFun (boxAt (J k) P a) Ms
      (fun y => tupleFun (boxAt (J k) P a) Ns g y - tupleInt a Ns g y) x|
      ≤ C * (ε/(2*(C+1))) := by
    refine hk _ (ε/(2*(C+1))) hε'.le ?_ x hx.1
    intro y hy
    rcases le_or_lt y c with hyc | hyc
    · exact hk1 y ⟨hy, le_trans hyc (le_max_right _ _)⟩
    · rw [tupleFun_vanish (boxAt (J k) P a) hvan y hyc.le,
        tupleInt_vanish a ha hvan Ns y hyc.le, sub_zero, abs_zero]
      exact hε'.le
  have hB : |tupleFun (boxAt (J k) P a) Ms (tupleInt a Ns g) x
      - tupleInt a Ms (tupleInt a Ns g) x| ≤ ε/2 := hk2 x hx
  have hC : C * (ε/(2*(C+1))) ≤ ε/2 := by
    rw [mul_div_assoc', div_le_iff₀ hden]
    nlinarith [hε.le, hC0]
  linarith

include E hd hm hw hq in
/-- One index of (21.5) is eventually bounded on a window, since it is
within one of its limit and that limit is continuous. -/
theorem side_bounded (ha : 0 < a) {g : ℝ → ℝ} (hg : Rank.Test a g)
    (Ms Ns : ℕ) (b : ℝ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ᶠ k in atTop, ∀ x ∈ Set.Icc (0:ℝ) b,
      |sideFun (boxAt (J k) P a) Ms Ns g x| ≤ S := by
  have hcont : Continuous (tupleInt a Ms (tupleInt a Ns g)) :=
    (tupleInt_smooth a Ms (tupleInt_smooth a Ns hg.1)).continuous
  obtain ⟨S0, hS0⟩ := (isCompact_Icc (a := (0:ℝ)) (b := b)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨|S0| + 1, by positivity, ?_⟩
  filter_upwards [side_uniform J P E hd hm hw hq ha hg Ms Ns b 1 one_pos] with k hk
  intro x hx
  have h1 := hk x hx
  have h2 : |tupleInt a Ms (tupleInt a Ns g) x| ≤ S0 := by
    have := hS0 x hx
    rwa [Real.norm_eq_abs] at this
  have h3 := abs_sub_abs_le_abs_sub (sideFun (boxAt (J k) P a) Ms Ns g x)
    (tupleInt a Ms (tupleInt a Ns g) x)
  have h4 : S0 ≤ |S0| := le_abs_self S0
  linarith

include E hd hm hw hq in
/-- **The two indices of (21.5) converge together, uniformly in the base
point.**  Their product is what the common evaluation averages, one base
point at a time, so this is the last step before the evaluation itself
is passed to the limit. -/
theorem side_prod_uniform (ha : 0 < a) {g f : ℝ → ℝ} (hg : Rank.Test a g)
    (hf : Rank.Test a f) (M₁ N₁ M₂ N₂ : ℕ) (b ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ Set.Icc (0:ℝ) b,
      |sideFun (boxAt (J k) P a) M₁ N₁ g x * sideFun (boxAt (J k) P a) M₂ N₂ f x
        - tupleInt a M₁ (tupleInt a N₁ g) x * tupleInt a M₂ (tupleInt a N₂ f) x|
          ≤ ε := by
  obtain ⟨S, hS0, hSk⟩ := side_bounded J P E hd hm hw hq ha hf M₂ N₂ b
  have hcont : Continuous (tupleInt a M₁ (tupleInt a N₁ g)) :=
    (tupleInt_smooth a M₁ (tupleInt_smooth a N₁ hg.1)).continuous
  obtain ⟨R0, hR0⟩ := (isCompact_Icc (a := (0:ℝ)) (b := b)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hden : (0:ℝ) < 2*(S + |R0| + 1) := by positivity
  have hη : 0 < ε/(2*(S + |R0| + 1)) := by positivity
  filter_upwards [hSk, side_uniform J P E hd hm hw hq ha hg M₁ N₁ b _ hη,
    side_uniform J P E hd hm hw hq ha hf M₂ N₂ b _ hη] with k h1 h2 h3
  intro x hx
  have e1 := h2 x hx
  have e2 := h3 x hx
  have e3 := h1 x hx
  have hR : |tupleInt a M₁ (tupleInt a N₁ g) x| ≤ |R0| := by
    have := hR0 x hx
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_abs_self R0)
  have key : sideFun (boxAt (J k) P a) M₁ N₁ g x *
        sideFun (boxAt (J k) P a) M₂ N₂ f x
      - tupleInt a M₁ (tupleInt a N₁ g) x * tupleInt a M₂ (tupleInt a N₂ f) x
      = (sideFun (boxAt (J k) P a) M₁ N₁ g x
            - tupleInt a M₁ (tupleInt a N₁ g) x) *
          sideFun (boxAt (J k) P a) M₂ N₂ f x
        + tupleInt a M₁ (tupleInt a N₁ g) x *
          (sideFun (boxAt (J k) P a) M₂ N₂ f x
            - tupleInt a M₂ (tupleInt a N₂ f) x) := by ring
  rw [key]
  refine (abs_add _ _).trans ?_
  rw [abs_mul, abs_mul]
  have b1 : |sideFun (boxAt (J k) P a) M₁ N₁ g x
        - tupleInt a M₁ (tupleInt a N₁ g) x| *
      |sideFun (boxAt (J k) P a) M₂ N₂ f x| ≤ (ε/(2*(S + |R0| + 1))) * S :=
    mul_le_mul e1 e3 (abs_nonneg _) hη.le
  have b2 : |tupleInt a M₁ (tupleInt a N₁ g) x| *
      |sideFun (boxAt (J k) P a) M₂ N₂ f x
        - tupleInt a M₂ (tupleInt a N₂ f) x|
      ≤ |R0| * (ε/(2*(S + |R0| + 1))) :=
    mul_le_mul hR e2 (abs_nonneg _) (abs_nonneg _)
  have b3 : (ε/(2*(S + |R0| + 1))) * S + |R0| * (ε/(2*(S + |R0| + 1))) ≤ ε := by
    rw [div_mul_eq_mul_div, mul_div_assoc', div_add_div_same, div_le_iff₀ hden]
    nlinarith [hε.le, hS0, abs_nonneg R0]
  linarith

include E hp hd hm hw hq in
/-- **The common evaluation of the two indices converges to the window
integral of the product of their limits.**  The evaluation is moved to
the limit by `Atoms.perturb`, using the uniform convergence of the
product and the bounded mass of the common measure; the fixed product of
the limits is then integrated by `Atoms.Regular.fixed`. -/
theorem side_eval_limit (ha : 0 < a) {g f : ℝ → ℝ} (hg : Rank.Test a g)
    (hf : Rank.Test a f) (M₁ N₁ M₂ N₂ : ℕ) :
    Tendsto (fun k => (commonAtoms (boxAt (J k) P a)).eval
        (fun x => sideFun (boxAt (J k) P a) M₁ N₁ g x *
          sideFun (boxAt (J k) P a) M₂ N₂ f x)) atTop
      (𝓝 (∫ x in (0:ℝ)..a, tupleInt a M₁ (tupleInt a N₁ g) x *
        tupleInt a M₂ (tupleInt a N₂ f) x)) := by
  have hreg := common_regular J P a E hp hd hm hw hq
  have hsm : ContDiff ℝ ∞ (fun x => tupleInt a M₁ (tupleInt a N₁ g) x *
      tupleInt a M₂ (tupleInt a N₂ f) x) :=
    (tupleInt_smooth a M₁ (tupleInt_smooth a N₁ hg.1)).mul
      (tupleInt_smooth a M₂ (tupleInt_smooth a N₂ hf.1))
  have hdiff : Tendsto (fun k => (commonAtoms (boxAt (J k) P a)).eval
      (fun x => sideFun (boxAt (J k) P a) M₁ N₁ g x *
        sideFun (boxAt (J k) P a) M₂ N₂ f x)
      - (commonAtoms (boxAt (J k) P a)).eval
        (fun x => tupleInt a M₁ (tupleInt a N₁ g) x *
          tupleInt a M₂ (tupleInt a N₂ f) x)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have he0 : 0 < ε/(2*(a+1)) := by positivity
    filter_upwards [side_prod_uniform J P E hd hm hw hq ha hg hf M₁ N₁ M₂ N₂ a _ he0,
      hreg.mass ha] with k hk hmass
    rw [Real.dist_eq, sub_zero]
    refine lt_of_le_of_lt (Atoms.perturb (hreg.1 k) hmass he0.le hk) ?_
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  have hfix := hreg.fixed ha hsm
  simpa using hdiff.add hfix


set_option maxHeartbeats 1600000 in
include E hp hd hm hw hq in
/-- **One block of the configurations of (21.5) converges to the window
integral.**  The gated sum over the four groups is the free sum of
`side_prod_eval` up to the configurations where a tuple meets its
partner, which `gate_four_le` bounds by the weight of the sharing pairs
times the whole weight of the other side; `share_pair_tendsto` sends that
to zero and `pair_abs_total_le` keeps the other factor bounded.  The free
sum is the common evaluation of the two indices, whose limit is
`side_eval_limit`. -/
theorem gate_block_limit (ha : 0 < a) {g f : ℝ → ℝ} (hg : Rank.Test a g)
    (hf : Rank.Test a f) (m₁ m₂ n₁ n₂ : ℕ) :
    Tendsto (fun k =>
      ∑ p₁ ∈ (univ : Finset ((Fin m₁ → (boxAt (J k) P a).Place) ×
          (Fin m₂ → (boxAt (J k) P a).Place))).filter
            (fun p => ∀ r r', p.1 r ≠ p.2 r'),
        ∑ p₂ ∈ (univ : Finset ((Fin n₁ → (boxAt (J k) P a).Place) ×
            (Fin n₂ → (boxAt (J k) P a).Place))).filter
              (fun p => ∀ r r', p.1 r ≠ p.2 r'),
          (pureProd (boxAt (J k) P a) p₁.1 * pureProd (boxAt (J k) P a) p₂.1) *
            (pureProd (boxAt (J k) P a) p₁.2 * pureProd (boxAt (J k) P a) p₂.2) *
            (commonAtoms (boxAt (J k) P a)).eval (fun x =>
              g (shiftOf (boxAt (J k) P a) p₁.1 +
                shiftOf (boxAt (J k) P a) p₂.1 + x) *
              f (shiftOf (boxAt (J k) P a) p₁.2 +
                shiftOf (boxAt (J k) P a) p₂.2 + x)))
      atTop (𝓝 (∫ x in (0:ℝ)..a, tupleInt a m₁ (tupleInt a n₁ g) x *
        tupleInt a m₂ (tupleInt a n₂ f) x)) := by
  classical
  obtain ⟨C, hC0, hCk⟩ := shift_eval_bound J P E hp hd hm hw hq ha hg hf
  set N := max (max m₁ m₂) (max n₁ n₂) with hN
  set W : ℝ := (a^N+1)*(a+1) with hW
  have hWnn : (0:ℝ) ≤ W := by
    rw [hW]
    exact mul_nonneg (by nlinarith [pow_nonneg ha.le N]) (by linarith [ha.le])
  have hK1 : (0:ℝ) ≤ absWeightBound W m₁ * absWeightBound W m₂ :=
    mul_nonneg (absWeightBound_nonneg hWnn _) (absWeightBound_nonneg hWnn _)
  have hK2 : (0:ℝ) ≤ absWeightBound W n₁ * absWeightBound W n₂ :=
    mul_nonneg (absWeightBound_nonneg hWnn _) (absWeightBound_nonneg hWnn _)
  have hlev : ∀ᶠ k in atTop, ∀ m ∈ Finset.range (N+1),
      (∑ j : (boxAt (J k) P a).Place,
        coordLog (J k) j.val ^ (m+1) / ((boxAt (J k) P a).p j - 1)) ≤ W := by
    refine (Filter.eventually_all_finset _).mpr fun m hmem => ?_
    filter_upwards [prime_weight_bound J P E hd hm hw hq ha m] with k hk
    refine hk.trans ?_
    have hmn : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)
    have h3 : (0:ℝ) ≤ a^N := pow_nonneg ha.le N
    have hpow : a^m ≤ a^N + 1 := by
      rcases le_or_lt 1 a with h1 | h1
      · have := pow_le_pow_right₀ h1 hmn
        linarith
      · have h2 : a^m ≤ 1 := pow_le_one₀ ha.le h1.le
        linarith
    rw [hW]
    exact mul_le_mul_of_nonneg_right hpow (by linarith [ha.le])
  have hfree := side_eval_limit J P E hp hd hm hw hq ha hg hf m₁ n₁ m₂ n₂
  have hb : Tendsto (fun k => C *
      ((∑ c₁ : Fin m₁ → (boxAt (J k) P a).Place,
          ∑ c₂ ∈ (univ : Finset (Fin m₂ → (boxAt (J k) P a).Place)).filter
            (fun c₂ => ¬ Disjoint (support (boxAt (J k) P a) c₁)
              (support (boxAt (J k) P a) c₂)),
            |pureProd (boxAt (J k) P a) c₁| * |pureProd (boxAt (J k) P a) c₂|) *
        (absWeightBound W n₁ * absWeightBound W n₂)
      + (absWeightBound W m₁ * absWeightBound W m₂) *
        (∑ c₁ : Fin n₁ → (boxAt (J k) P a).Place,
          ∑ c₂ ∈ (univ : Finset (Fin n₂ → (boxAt (J k) P a).Place)).filter
            (fun c₂ => ¬ Disjoint (support (boxAt (J k) P a) c₁)
              (support (boxAt (J k) P a) c₂)),
            |pureProd (boxAt (J k) P a) c₁| * |pureProd (boxAt (J k) P a) c₂|)))
      atTop (𝓝 0) := by
    have t1 := (share_pair_tendsto J P E hd hm hw hq ha m₁ m₂).mul_const
      (absWeightBound W n₁ * absWeightBound W n₂)
    have t2 := (share_pair_tendsto J P E hd hm hw hq ha n₁ n₂).const_mul
      (absWeightBound W m₁ * absWeightBound W m₂)
    have t3 := (t1.add t2).const_mul C
    simpa using t3
  have hdiff : Tendsto (fun k =>
      (∑ p₁ ∈ (univ : Finset ((Fin m₁ → (boxAt (J k) P a).Place) ×
          (Fin m₂ → (boxAt (J k) P a).Place))).filter
            (fun p => ∀ r r', p.1 r ≠ p.2 r'),
        ∑ p₂ ∈ (univ : Finset ((Fin n₁ → (boxAt (J k) P a).Place) ×
            (Fin n₂ → (boxAt (J k) P a).Place))).filter
              (fun p => ∀ r r', p.1 r ≠ p.2 r'),
          (pureProd (boxAt (J k) P a) p₁.1 * pureProd (boxAt (J k) P a) p₂.1) *
            (pureProd (boxAt (J k) P a) p₁.2 * pureProd (boxAt (J k) P a) p₂.2) *
            (commonAtoms (boxAt (J k) P a)).eval (fun x =>
              g (shiftOf (boxAt (J k) P a) p₁.1 +
                shiftOf (boxAt (J k) P a) p₂.1 + x) *
              f (shiftOf (boxAt (J k) P a) p₁.2 +
                shiftOf (boxAt (J k) P a) p₂.2 + x)))
      - (commonAtoms (boxAt (J k) P a)).eval
          (fun x => sideFun (boxAt (J k) P a) m₁ n₁ g x *
            sideFun (boxAt (J k) P a) m₂ n₂ f x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hCk, hlev] with k hCkk hlevk
    rw [Real.norm_eq_abs]
    have hΦ : ∀ (A : Fin m₁ → (boxAt (J k) P a).Place)
        (A' : Fin m₂ → (boxAt (J k) P a).Place)
        (D : Fin n₁ → (boxAt (J k) P a).Place)
        (D' : Fin n₂ → (boxAt (J k) P a).Place),
        |(commonAtoms (boxAt (J k) P a)).eval (fun x =>
          g (shiftOf (boxAt (J k) P a) A + shiftOf (boxAt (J k) P a) D + x) *
          f (shiftOf (boxAt (J k) P a) A' + shiftOf (boxAt (J k) P a) D' + x))| ≤ C :=
      fun A A' D D' => hCkk _ _
        (add_nonneg (shiftOf_nonneg _ _) (shiftOf_nonneg _ _))
        (add_nonneg (shiftOf_nonneg _ _) (shiftOf_nonneg _ _))
    have hG2 := gate_pair_to_four (boxAt (J k) P a)
      (F := fun (A : Fin m₁ → (boxAt (J k) P a).Place)
        (A' : Fin m₂ → (boxAt (J k) P a).Place)
        (D : Fin n₁ → (boxAt (J k) P a).Place)
        (D' : Fin n₂ → (boxAt (J k) P a).Place) =>
        (pureProd (boxAt (J k) P a) A * pureProd (boxAt (J k) P a) D) *
          (pureProd (boxAt (J k) P a) A' * pureProd (boxAt (J k) P a) D') *
          (commonAtoms (boxAt (J k) P a)).eval (fun x =>
            g (shiftOf (boxAt (J k) P a) A + shiftOf (boxAt (J k) P a) D + x) *
            f (shiftOf (boxAt (J k) P a) A' + shiftOf (boxAt (J k) P a) D' + x)))
    have hF1 := side_prod_eval (boxAt (J k) P a) (commonAtoms (boxAt (J k) P a))
      m₁ n₁ m₂ n₂ g f
    have hF2 := side_pair_to_four (boxAt (J k) P a)
      (F := fun (A : Fin m₁ → (boxAt (J k) P a).Place)
        (A' : Fin m₂ → (boxAt (J k) P a).Place)
        (D : Fin n₁ → (boxAt (J k) P a).Place)
        (D' : Fin n₂ → (boxAt (J k) P a).Place) =>
        (pureProd (boxAt (J k) P a) A * pureProd (boxAt (J k) P a) D) *
          (pureProd (boxAt (J k) P a) A' * pureProd (boxAt (J k) P a) D') *
          (commonAtoms (boxAt (J k) P a)).eval (fun x =>
            g (shiftOf (boxAt (J k) P a) A + shiftOf (boxAt (J k) P a) D + x) *
            f (shiftOf (boxAt (J k) P a) A' + shiftOf (boxAt (J k) P a) D' + x)))
    rw [hG2, hF1, hF2]
    refine le_trans (gate_four_le (boxAt (J k) P a) hC0
      (fun u v => (commonAtoms (boxAt (J k) P a)).eval
        (fun x => g (u + x) * f (v + x))) m₁ m₂ n₁ n₂ hΦ) ?_
    have hTot1 := pair_abs_total_le (boxAt (J k) P a) hWnn m₁ m₂
      (fun m hmn => hlevk m (Finset.mem_range.mpr (Nat.lt_succ_of_le
        (hmn.trans (le_max_left _ _)))))
    have hTot2 := pair_abs_total_le (boxAt (J k) P a) hWnn n₁ n₂
      (fun m hmn => hlevk m (Finset.mem_range.mpr (Nat.lt_succ_of_le
        (hmn.trans (le_max_right _ _)))))
    have hSh1 : (0:ℝ) ≤ ∑ c₁ : Fin m₁ → (boxAt (J k) P a).Place,
        ∑ c₂ ∈ (univ : Finset (Fin m₂ → (boxAt (J k) P a).Place)).filter
          (fun c₂ => ¬ Disjoint (support (boxAt (J k) P a) c₁)
            (support (boxAt (J k) P a) c₂)),
          |pureProd (boxAt (J k) P a) c₁| * |pureProd (boxAt (J k) P a) c₂| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have hSh2 : (0:ℝ) ≤ ∑ c₁ : Fin n₁ → (boxAt (J k) P a).Place,
        ∑ c₂ ∈ (univ : Finset (Fin n₂ → (boxAt (J k) P a).Place)).filter
          (fun c₂ => ¬ Disjoint (support (boxAt (J k) P a) c₁)
            (support (boxAt (J k) P a) c₂)),
          |pureProd (boxAt (J k) P a) c₁| * |pureProd (boxAt (J k) P a) c₂| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    refine mul_le_mul_of_nonneg_left ?_ hC0
    have e1 := mul_le_mul_of_nonneg_left hTot2 hSh1
    have e2 := mul_le_mul_of_nonneg_right hTot1 hSh2
    linarith
  have hsum := hdiff.add hfree
  simpa using hsum


set_option maxHeartbeats 1600000 in
include E hp hd hm hw hq in
/-- **The configurations of (21.5) converge, the blocks collapsing into
binomial coefficients.**  Each block converges by `gate_block_limit`, and
a finite sum of convergent sequences converges to the sum of the limits;
the limit of a block depends on its two subsets only through their sizes,
so `sum_card_choose` turns the two sums over subsets into the binomial
counts of the manuscript. -/
theorem config_limit (ha : 0 < a) {g f : ℝ → ℝ} (hg : Rank.Test a g)
    (hf : Rank.Test a f) (Mn Nn : ℕ) :
    Tendsto (fun k => ∑ K₁ : Finset (Fin Mn), ∑ K₂ : Finset (Fin Nn),
      ∑ p₁ ∈ (univ : Finset ((Fin K₁.card → (boxAt (J k) P a).Place) ×
          (Fin (univ \ K₁).card → (boxAt (J k) P a).Place))).filter
            (fun p => ∀ r r', p.1 r ≠ p.2 r'),
        ∑ p₂ ∈ (univ : Finset ((Fin K₂.card → (boxAt (J k) P a).Place) ×
            (Fin (univ \ K₂).card → (boxAt (J k) P a).Place))).filter
              (fun p => ∀ r r', p.1 r ≠ p.2 r'),
          (pureProd (boxAt (J k) P a) p₁.1 * pureProd (boxAt (J k) P a) p₂.1) *
            (pureProd (boxAt (J k) P a) p₁.2 * pureProd (boxAt (J k) P a) p₂.2) *
            (commonAtoms (boxAt (J k) P a)).eval (fun x =>
              g (shiftOf (boxAt (J k) P a) p₁.1 +
                shiftOf (boxAt (J k) P a) p₂.1 + x) *
              f (shiftOf (boxAt (J k) P a) p₁.2 +
                shiftOf (boxAt (J k) P a) p₂.2 + x)))
      atTop (𝓝 (∑ s ∈ Finset.range (Mn+1), ∑ t ∈ Finset.range (Nn+1),
        (Mn.choose s : ℝ) * (Nn.choose t : ℝ) *
          ∫ x in (0:ℝ)..a, tupleInt a s (tupleInt a t g) x *
            tupleInt a (Mn - s) (tupleInt a (Nn - t) f) x)) := by
  classical
  have h2 : (∑ K₁ : Finset (Fin Mn), ∑ K₂ : Finset (Fin Nn),
        ∫ x in (0:ℝ)..a, tupleInt a K₁.card (tupleInt a K₂.card g) x *
          tupleInt a (univ \ K₁).card (tupleInt a (univ \ K₂).card f) x)
      = ∑ s ∈ Finset.range (Mn+1), ∑ t ∈ Finset.range (Nn+1),
        (Mn.choose s : ℝ) * (Nn.choose t : ℝ) *
          ∫ x in (0:ℝ)..a, tupleInt a s (tupleInt a t g) x *
            tupleInt a (Mn - s) (tupleInt a (Nn - t) f) x := by
    simp only [card_sdiff_univ]
    rw [sum_card_choose (m := Mn) (F := fun s => ∑ K₂ : Finset (Fin Nn),
      ∫ x in (0:ℝ)..a, tupleInt a s (tupleInt a K₂.card g) x *
        tupleInt a (Mn - s) (tupleInt a (Nn - K₂.card) f) x)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sum_card_choose (m := Nn) (F := fun t =>
        ∫ x in (0:ℝ)..a, tupleInt a s (tupleInt a t g) x *
          tupleInt a (Mn - s) (tupleInt a (Nn - t) f) x), Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [← h2]
  exact tendsto_finset_sum _ fun K₁ _ => tendsto_finset_sum _ fun K₂ _ =>
    gate_block_limit J P E hp hd hm hw hq ha hg hf K₁.card (univ \ K₁).card
      K₂.card (univ \ K₂).card


include E hp hd hm hw hq in
/-- **The pairs of (21.5) whose supports meet vanish in the limit.**
These are the configurations the main term of `mixed_exact` discards:
only the pairs with disjoint supports -- those where each prime carries
derivatives of one factor alone -- survive `pair_main_cross_zero`.  Their
weight is bounded by `nonpure_config_le` and sent to zero by
`share_pair_tendsto`. -/
theorem nonpure_config_tendsto (ha : 0 < a) {g f : ℝ → ℝ} (hg : Rank.Test a g)
    (hf : Rank.Test a f) (m n : ℕ) :
    Tendsto (fun k => ∑ c : Fin m → (boxAt (J k) P a).Place,
      ∑ e ∈ (univ : Finset (Fin n → (boxAt (J k) P a).Place)).filter
        (fun e => ¬ Disjoint (support (boxAt (J k) P a) c)
          (support (boxAt (J k) P a) e)),
        pureProd (boxAt (J k) P a) c * pureProd (boxAt (J k) P a) e *
          (∑ T₁ ∈ (support (boxAt (J k) P a) c).powerset,
            ∑ T₂ ∈ (support (boxAt (J k) P a) e).powerset,
              (commonAtoms (boxAt (J k) P a)).eval (fun x =>
                g (((∑ j ∈ T₁, coordLog (J k) j.val) +
                  ∑ j ∈ T₂, coordLog (J k) j.val) + x) *
                f (((∑ j ∈ support (boxAt (J k) P a) c \ T₁, coordLog (J k) j.val) +
                  ∑ j ∈ support (boxAt (J k) P a) e \ T₂, coordLog (J k) j.val) + x))))
      atTop (𝓝 0) := by
  classical
  obtain ⟨C, hC0, hCk⟩ := shift_eval_bound J P E hp hd hm hw hq ha hg hf
  have hb : Tendsto (fun k => (2^m * 2^n * C) *
      ∑ c : Fin m → (boxAt (J k) P a).Place,
        ∑ e ∈ (univ : Finset (Fin n → (boxAt (J k) P a).Place)).filter
          (fun e => ¬ Disjoint (support (boxAt (J k) P a) c)
            (support (boxAt (J k) P a) e)),
          |pureProd (boxAt (J k) P a) c| * |pureProd (boxAt (J k) P a) e|)
      atTop (𝓝 0) := by
    have t1 := (share_pair_tendsto J P E hd hm hw hq ha m n).const_mul
      ((2:ℝ)^m * 2^n * C)
    simpa using t1
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hCk] with k hCkk
  rw [Real.norm_eq_abs]
  exact nonpure_config_le (boxAt (J k) P a) hC0
    (fun u v => (commonAtoms (boxAt (J k) P a)).eval
      (fun x => g (u + x) * f (v + x))) m n
    (fun u v hu hv => hCkk u v hu hv)


include E hd hm hw hq in
/-- **The weight of the tuples, charged the inverse factors of their own
places, vanishes in the limit.**  This is the estimate the overlap
configurations of (21.5) need: a prime lying in both subsets carries an
inverse factor beyond the one its place already has, and
`share_pow_tendsto` sends the square of the share to zero. -/
theorem place_sum_weight_tendsto (ha : 0 < a) (nn : ℕ) :
    Tendsto (fun k => ∑ t : Fin nn → (boxAt (J k) P a).Place,
      |pureProd (boxAt (J k) P a) t| *
        ∑ j ∈ support (boxAt (J k) P a) t, 1/((boxAt (J k) P a).p j - 1))
      atTop (𝓝 0) := by
  classical
  set W : ℝ := (a^nn+1)*(a+1) with hW
  have hWnn : (0:ℝ) ≤ W := by
    rw [hW]
    exact mul_nonneg (by nlinarith [pow_nonneg ha.le nn]) (by linarith [ha.le])
  have hlev : ∀ᶠ k in atTop, ∀ m ∈ Finset.range (nn+1),
      (∑ j : (boxAt (J k) P a).Place,
        coordLog (J k) j.val ^ (m+1) / ((boxAt (J k) P a).p j - 1)) ≤ W := by
    refine (Filter.eventually_all_finset _).mpr fun m hmem => ?_
    filter_upwards [prime_weight_bound J P E hd hm hw hq ha m] with k hk
    refine hk.trans ?_
    have hmn : m ≤ nn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)
    have h3 : (0:ℝ) ≤ a^nn := pow_nonneg ha.le nn
    have hpow : a^m ≤ a^nn + 1 := by
      rcases le_or_lt 1 a with h1 | h1
      · have := pow_le_pow_right₀ h1 hmn
        linarith
      · have h2 : a^m ≤ 1 := pow_le_one₀ ha.le h1.le
        linarith
    rw [hW]
    exact mul_le_mul_of_nonneg_right hpow (by linarith [ha.le])
  have hzero : Tendsto (fun k => (∑ j : (boxAt (J k) P a).Place,
      coordLog (J k) j.val / ((boxAt (J k) P a).p j - 1) *
        (1/((boxAt (J k) P a).p j - 1))) * placeWeightConst a W nn)
      atTop (𝓝 0) := by
    have h := (share_pow_tendsto J P E hd hm hw hq ha (n := 1) le_rfl).mul_const
      (placeWeightConst a W nn)
    rw [zero_mul] at h
    refine h.congr fun k => ?_
    have hsum : (∑ j : (boxAt (J k) P a).Place,
        coordLog (J k) j.val ^ 1 / ((boxAt (J k) P a).p j - 1) *
          (1/((boxAt (J k) P a).p j - 1)))
        = ∑ j : (boxAt (J k) P a).Place,
          coordLog (J k) j.val / ((boxAt (J k) P a).p j - 1) *
            (1/((boxAt (J k) P a).p j - 1)) :=
      Finset.sum_congr rfl fun j _ => by rw [pow_one]
    rw [hsum]
  refine squeeze_zero' (Filter.Eventually.of_forall fun k => ?_) ?_ hzero
  · refine Finset.sum_nonneg fun t _ => mul_nonneg (abs_nonneg _) ?_
    exact Finset.sum_nonneg fun j _ => by
      have := place_sub_pos (boxAt (J k) P a) j
      positivity
  · filter_upwards [hlev] with k hk
    exact place_sum_weight_le (boxAt (J k) P a) hWnn ha.le nn
      (fun m hmn => hk m (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)))
      (fun j => coordLog_le (J k) P a j)


include E hd hm hw hq in
/-- The majorant the overlap configurations and the correction of (21.5)
share: the weight of the pairs, each charged the inverse factors of the
primes of its joint support. -/
theorem pair_place_sum_tendsto (ha : 0 < a) (m n : ℕ) :
    Tendsto (fun k => ∑ c : Fin m → (boxAt (J k) P a).Place,
      ∑ e : Fin n → (boxAt (J k) P a).Place,
        |pureProd (boxAt (J k) P a) (Fin.append c e)| *
          ∑ j ∈ jointSupport (boxAt (J k) P a) c e,
            1/((boxAt (J k) P a).p j - 1)) atTop (𝓝 0) := by
  classical
  refine (place_sum_weight_tendsto J P E hd hm hw hq ha (m+n)).congr fun k => ?_
  rw [sum_append (B := boxAt (J k) P a)
    (F := fun t => |pureProd (boxAt (J k) P a) t| *
      ∑ j ∈ support (boxAt (J k) P a) t, 1/((boxAt (J k) P a).p j - 1)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
  simp only [jointSupport, support_append]


include E hp hd hm hw hq in
/-- **The overlap configurations of (21.5) vanish in the limit.**  Bound
each pair by `overlap_config_le` and sum: the majorant is the weight of
the pairs charged the inverse factors of their primes, which
`pair_place_sum_tendsto` sends to zero. -/
theorem overlap_tendsto (ha : 0 < a) {g f : ℝ → ℝ} (hg : Rank.Test a g)
    (hf : Rank.Test a f) (m n : ℕ) :
    Tendsto (fun k => ∑ c : Fin m → (boxAt (J k) P a).Place,
      ∑ e : Fin n → (boxAt (J k) P a).Place,
        ∑ q ∈ ((jointSupport (boxAt (J k) P a) c e).powerset ×ˢ
            (jointSupport (boxAt (J k) P a) c e).powerset).filter
              (fun q => ∃ j ∈ jointSupport (boxAt (J k) P a) c e,
                j ∈ q.1 ∧ j ∈ q.2),
          (∏ j ∈ jointSupport (boxAt (J k) P a) c e,
              blockVal (coordLog (J k) j.val) ((boxAt (J k) P a).p j)
                (multi c j) (multi e j) (decide (j ∈ q.1)) (decide (j ∈ q.2))) *
            (commonAtoms (boxAt (J k) P a)).eval (fun x =>
              g ((∑ j ∈ q.1, coordLog (J k) j.val) + x) *
              f ((∑ j ∈ q.2, coordLog (J k) j.val) + x)))
      atTop (𝓝 0) := by
  classical
  obtain ⟨C, hC0, hCk⟩ := shift_eval_bound J P E hp hd hm hw hq ha hg hf
  have hb : Tendsto (fun k => (4^(m+n) * 8^(m+n) * C) *
      ∑ c : Fin m → (boxAt (J k) P a).Place,
        ∑ e : Fin n → (boxAt (J k) P a).Place,
          |pureProd (boxAt (J k) P a) (Fin.append c e)| *
            ∑ j ∈ jointSupport (boxAt (J k) P a) c e,
              1/((boxAt (J k) P a).p j - 1)) atTop (𝓝 0) := by
    simpa using (pair_place_sum_tendsto J P E hd hm hw hq ha m n).const_mul
      ((4:ℝ)^(m+n) * 8^(m+n) * C)
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hCk] with k hCkk
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  exact overlap_config_le (boxAt (J k) P a) hC0 c e
    (fun Tu Tv => (commonAtoms (boxAt (J k) P a)).eval (fun x =>
      g ((∑ j ∈ Tu, coordLog (J k) j.val) + x) *
      f ((∑ j ∈ Tv, coordLog (J k) j.val) + x)))
    (fun Tu Tv => hCkk _ _
      (Finset.sum_nonneg fun j _ => coordLog_place_nonneg (boxAt (J k) P a) j)
      (Finset.sum_nonneg fun j _ => coordLog_place_nonneg (boxAt (J k) P a) j))

include E hp hd hm hw hq in
/-- **The correction of (21.5) vanishes in the limit.**  The correction of
`mixed_exact` is bounded at each configuration by `corr_config_le`, and
summing over the pairs gives the same majorant as the overlap
configurations. -/
theorem corr_pairs_tendsto (ha : 0 < a) {g f : ℝ → ℝ} (hg : Rank.Test a g)
    (hf : Rank.Test a f) (m n : ℕ) :
    Tendsto (fun k => ∑ c : Fin m → (boxAt (J k) P a).Place,
      ∑ e : Fin n → (boxAt (J k) P a).Place,
        ∑ q ∈ (jointSupport (boxAt (J k) P a) c e).powerset ×ˢ
            (jointSupport (boxAt (J k) P a) c e).powerset,
          (∏ j ∈ jointSupport (boxAt (J k) P a) c e,
              blockVal (coordLog (J k) j.val) ((boxAt (J k) P a).p j)
                (multi c j) (multi e j) (decide (j ∈ q.1)) (decide (j ∈ q.2))) *
            corrPairSet (boxAt (J k) P a) g f
              (∑ j ∈ q.1, coordLog (J k) j.val)
              (∑ j ∈ q.2, coordLog (J k) j.val)
              (jointSupport (boxAt (J k) P a) c e))
      atTop (𝓝 0) := by
  classical
  obtain ⟨G, hG0, hG⟩ := test_bound hg
  obtain ⟨Fb, hF0, hF⟩ := test_bound hf
  have hb : Tendsto (fun k => (4^(m+n) * 8^(m+n) * (G * Fb * (a+1))) *
      ∑ c : Fin m → (boxAt (J k) P a).Place,
        ∑ e : Fin n → (boxAt (J k) P a).Place,
          |pureProd (boxAt (J k) P a) (Fin.append c e)| *
            ∑ j ∈ jointSupport (boxAt (J k) P a) c e,
              1/((boxAt (J k) P a).p j - 1)) atTop (𝓝 0) := by
    simpa using (pair_place_sum_tendsto J P E hd hm hw hq ha m n).const_mul
      ((4:ℝ)^(m+n) * 8^(m+n) * (G * Fb * (a+1)))
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [(common_regular J P a E hp hd hm hw hq).mass ha] with k hmass
  have hmt : totalMass (boxAt (J k) P a) ≤ a + 1 := by
    rw [totalMass_eq]; exact hmass
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  exact corr_config_le (boxAt (J k) P a) hG0 hF0 hG hF ha.le hmt c e

set_option maxHeartbeats 1600000 in
include E hp hd hm hw hq in
/-- **The mixed coefficients of (21.5).**  Along the sequence the pair
functional of the product action against a monomial converges to the test
coefficient of the manuscript: the exact sum of `mixed_exact` regroups by
`mixed_regroup`, the gated configurations converge by `config_limit`
through `config_sum_split`, the three remaining groups vanish, and the
limit value is the coefficient by `config_value`. -/
theorem mixed_coefficients_limit (ha : 0 < a) {g f : ℝ → ℝ}
    (hg : Rank.Test a g) (hf : Rank.Test a f) (Mn Nn : ℕ) :
    Tendsto (fun k => pairFunctional (boxAt (J k) P a) (extension a g)
      (extension a f) (DiffTrace.power Mn Nn)) atTop
      (𝓝 (DiffTrace.coeffTest a g f Mn Nn)) := by
  classical
  have hA := (config_limit J P E hp hd hm hw hq ha hg hf Mn Nn).congr
    (fun k => (config_sum_split (boxAt (J k) P a)
      (fun u v => (commonAtoms (boxAt (J k) P a)).eval
        (fun x => g (u + x) * f (v + x)))).symm)
  have hB := nonpure_config_tendsto J P E hp hd hm hw hq ha hg hf Mn Nn
  have hC := overlap_tendsto J P E hp hd hm hw hq ha hg hf Mn Nn
  have hD := corr_pairs_tendsto J P E hp hd hm hw hq ha hg hf Mn Nn
  have h5 := (((hA.sub hB).add hC).sub hD).const_mul ((-1:ℝ)^(Mn+Nn))
  have hlim : (-1:ℝ)^(Mn+Nn) *
      ((((∑ s ∈ Finset.range (Mn+1), ∑ t ∈ Finset.range (Nn+1),
          (Mn.choose s : ℝ) * (Nn.choose t : ℝ) *
            ∫ x in (0:ℝ)..a, tupleInt a s (tupleInt a t g) x *
              tupleInt a (Mn - s) (tupleInt a (Nn - t) f) x) - 0) + 0) - 0)
      = DiffTrace.coeffTest a g f Mn Nn := by
    rw [config_value ha hg hf Mn Nn]
    ring
  rw [← hlim]
  refine h5.congr fun k => ?_
  rw [mixed_exact (J k) P ha hg hf Mn Nn]
  congr 1
  exact (mixed_regroup (boxAt (J k) P a)
    (fun u v => (commonAtoms (boxAt (J k) P a)).eval
      (fun x => g (u + x) * f (v + x)))
    (fun S u v => corrPairSet (boxAt (J k) P a) g f u v S)).symm

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
