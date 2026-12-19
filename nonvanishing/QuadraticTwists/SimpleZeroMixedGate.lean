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
open scoped Classical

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

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
