import QuadraticTwists.SimpleZeroExpansion

/-! §21.1, towards (21.4) at order one.

`single_first` leaves a sum over single primes `p` of `l_p/(p-1)`
against the common squarefree sum restricted to indices divisible by
`p`, with `p` removed from the `1/φ` weight.  Here that inner sum is
reindexed by the involution that inserts or deletes `p`, which turns it
into the common sum with the profile evaluated at the shifted argument.
The identities are exact. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve Filter Topology Finset Real Squarefree Typical HarmonicBox
open scoped Classical

variable (B : Box)

/-- Insert or delete one prime from a squarefree index. -/
def flipAt (j : B.Place) (d : Divisor B.Place) : Divisor B.Place :=
  fun i => if i = j then !d i else d i

theorem flipAt_self (j : B.Place) (d : Divisor B.Place) :
    flipAt B j d j = !d j := by
  rw [flipAt, if_pos rfl]

theorem flipAt_of_ne {j i : B.Place} (h : i ≠ j) (d : Divisor B.Place) :
    flipAt B j d i = d i := by
  rw [flipAt, if_neg h]

theorem flipAt_involutive (j : B.Place) : Function.Involutive (flipAt B j) := by
  intro d
  funext i
  by_cases h : i = j
  · subst h; rw [flipAt_self, flipAt_self, Bool.not_not]
  · rw [flipAt_of_ne B h, flipAt_of_ne B h]

/-- Reindexing of a sum over the indices containing one prime. -/
theorem sum_flip (j : B.Place) (F : Divisor B.Place → ℝ) :
    (∑ d : Divisor B.Place, if d j then F d else 0) =
      ∑ c : Divisor B.Place, if c j then 0 else F (flipAt B j c) := by
  refine (Fintype.sum_bijective (flipAt B j) (flipAt_involutive B j).bijective
    (fun c => if c j then 0 else F (flipAt B j c))
    (fun d => if d j then F d else 0) fun c => ?_).symm
  cases hc : c j <;> simp [flipAt_self, hc]

/-- A product over the squarefree index after inserting one prime,
when every local factor is one at an absent prime. -/
theorem prod_flip (j : B.Place) (h : B.Place → Bool → ℝ) (h1 : ∀ i, h i false = 1)
    {c : Divisor B.Place} (hc : c j = false) :
    (∏ i, h i (flipAt B j c i)) = h j true * ∏ i, h i (c i) := by
  rw [← Finset.mul_prod_erase _ (fun i => h i (flipAt B j c i)) (mem_univ j),
    ← Finset.mul_prod_erase _ (fun i => h i (c i)) (mem_univ j)]
  simp only [flipAt_self, hc, Bool.not_false, h1 j, one_mul]
  congr 1
  exact prod_congr rfl fun i hi => by rw [flipAt_of_ne B (Finset.ne_of_mem_erase hi)]

theorem index_flip (j : B.Place) {c : Divisor B.Place} (hc : c j = false) :
    index B.p (flipAt B j c) = B.p j * index B.p c :=
  prod_flip B j (fun i b => if b then B.p i else 1) (fun _ => rfl) hc

theorem weight_flip (j : B.Place) {c : Divisor B.Place} (hc : c j = false) :
    Squarefree.weight B.p (flipAt B j c) = 1/(B.p j - 1) * Squarefree.weight B.p c :=
  prod_flip B j (fun i b => Squarefree.mass (B.p i) b) (fun _ => rfl) hc

theorem drop_flip (j : B.Place) {c : Divisor B.Place} (hc : c j = false) :
    (fun i => flipAt B j c i && !decide (i = j)) = c := by
  funext i
  by_cases h : i = j
  · subst h; rw [flipAt_self, hc]; simp
  · rw [flipAt_of_ne B h]; simp [h]

/-- The inner sum of `single_first`, reindexed: the distinguished prime
is removed from the index and reappears in the profile argument. -/
theorem inner_flip (j : B.Place) (w : ℝ → ℝ) :
    (∑ d : Divisor B.Place, if d j then
        Squarefree.weight B.p (fun i => d i && !decide (i = j)) * profileOf B w d else 0) =
      ∑ c : Divisor B.Place, if c j then 0 else
        Squarefree.weight B.p c * profileOf B w (flipAt B j c) := by
  rw [sum_flip]
  refine sum_congr rfl fun c _ => ?_
  cases hc : c j
  · rw [if_neg (by simp [hc]), if_neg (by simp [hc]), drop_flip B j hc]
  · rw [if_pos (by simp [hc]), if_pos (by simp [hc])]

theorem boxAt_J (I : Instance) (P : Finset ℕ) (a : ℝ) : (boxAt I P a).J = I := rfl

theorem place_pos (j : B.Place) : 0 < B.p j := zero_lt_one.trans (B.prime_gt j)

theorem index_pos (d : Divisor B.Place) : 0 < index B.p d :=
  zero_lt_one.trans_le (ix_one B d)

/-- The profile at an index with one prime inserted. -/
theorem profile_flip (I : Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ)
    (j : (boxAt I P a).Place) {c : Divisor (boxAt I P a).Place} (hc : c j = false) :
    profileOf (boxAt I P a) (extension a g) (flipAt (boxAt I P a) j c) =
      Squarefree.cut (boxAt I P a).p (boxAt I P a).X (flipAt (boxAt I P a) j c) *
        g (log ((boxAt I P a).p j) / T I + log (index (boxAt I P a).p c) / T I) := by
  rw [profileOf, argument I P g ha (ix_one _ _), index_flip _ j hc,
    Real.log_mul (place_pos _ j).ne' (index_pos _ c).ne', add_div]

/-- The cutoff may be taken before the insertion: where the two differ,
the profile argument already exceeds the support of the test. -/
theorem cut_flip_profile {a : ℝ} {g : ℝ → ℝ} (hg : Rank.Test a g)
    (hX : log B.X = a * T B.J) (j : B.Place)
    {c : Divisor B.Place} (hc : c j = false) :
    Squarefree.cut B.p B.X (flipAt B j c) *
        g (log (B.p j) / T B.J + log (index B.p c) / T B.J) =
      Squarefree.cut B.p B.X c *
        g (log (B.p j) / T B.J + log (index B.p c) / T B.J) := by
  obtain ⟨-, c₀, hc₀, hzero⟩ := hg
  have hT := T_positive B.J
  have hp := place_pos B j
  have hi := index_pos B c
  have hidx : index B.p (flipAt B j c) = B.p j * index B.p c := index_flip B j hc
  simp only [Squarefree.cut]
  by_cases hflip : index B.p (flipAt B j c) ≤ B.X
  · have hle : index B.p c ≤ B.X := by
      refine le_trans ?_ hflip
      rw [hidx]
      nlinarith [B.prime_gt j]
    rw [if_pos hflip, if_pos hle]
  · rw [if_neg hflip]
    by_cases hle : index B.p c ≤ B.X
    · have hgt : a * T B.J < log (B.p j) + log (index B.p c) := by
        have h0 := not_le.mp hflip
        rw [hidx] at h0
        have h2 : log B.X < log (B.p j * index B.p c) :=
          Real.log_lt_log (lt_of_lt_of_le (by positivity) hle) h0
        rwa [hX, Real.log_mul hp.ne' hi.ne'] at h2
      have hzz : g (log (B.p j) / T B.J + log (index B.p c) / T B.J) = 0 := by
        refine hzero _ (le_trans hc₀.le ?_)
        rw [div_add_div_same, le_div_iff₀ hT]
        linarith
      rw [hzz, zero_mul, mul_zero]
    · rw [if_neg hle, zero_mul]

/-- The inner sum of `single_first` with the distinguished prime moved
into the profile argument and the cutoff taken before the insertion. -/
theorem inner_shifted (I : Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg : Rank.Test a g) (j : (boxAt I P a).Place) :
    (∑ d : Divisor (boxAt I P a).Place, if d j then
        Squarefree.weight (boxAt I P a).p (fun i => d i && !decide (i = j)) *
          profileOf (boxAt I P a) (extension a g) d else 0) =
      ∑ c : Divisor (boxAt I P a).Place, if c j then 0 else
        Squarefree.weight (boxAt I P a).p c *
          (Squarefree.cut (boxAt I P a).p (boxAt I P a).X c *
            g (log ((boxAt I P a).p j) / T I + log (index (boxAt I P a).p c) / T I)) := by
  rw [inner_flip]
  refine sum_congr rfl fun c _ => ?_
  cases hc : c j
  · have hcut := cut_flip_profile (boxAt I P a) hg (log_boxAt I P a) j hc
    rw [boxAt_J] at hcut
    rw [if_neg (by simp [hc]), if_neg (by simp [hc]), profile_flip I P ha g j hc, hcut]
  · rw [if_pos (by simp [hc]), if_pos (by simp [hc])]

theorem commonAtoms_eval (f : ℝ → ℝ) :
    (commonAtoms B).eval f =
      ∑ c : Divisor B.Place, Squarefree.weight B.p c * Squarefree.cut B.p B.X c /
        (B.c * T B.J) * f (log (index B.p c) / T B.J) := rfl

/-- The correction from the common indices that already contain the
distinguished prime. -/
def corrAt (g : ℝ → ℝ) (u : ℝ) (j : B.Place) : ℝ :=
  ∑ c : Divisor B.Place, if c j then
    Squarefree.weight B.p c * Squarefree.cut B.p B.X c / (B.c * T B.J) *
      g (u + log (index B.p c) / T B.J) else 0

/-- The normalized inner sum is the shifted common evaluation minus the
correction. -/
theorem inner_div (g : ℝ → ℝ) (u : ℝ) (j : B.Place) :
    (∑ c : Divisor B.Place, if c j then 0 else
        Squarefree.weight B.p c *
          (Squarefree.cut B.p B.X c * g (u + log (index B.p c) / T B.J)))
        / (B.c * T B.J) =
      (commonAtoms B).eval (fun x => g (u + x)) - corrAt B g u j := by
  rw [Finset.sum_div, commonAtoms_eval, corrAt, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  cases hc : c j
  · rw [if_neg (by simp [hc]), if_neg (by simp [hc]), sub_zero]
    show _ = Squarefree.weight B.p c * Squarefree.cut B.p B.X c / (B.c * T B.J) * _
    ring
  · rw [if_pos (by simp [hc]), if_pos (by simp [hc]), zero_div]
    show 0 = Squarefree.weight B.p c * Squarefree.cut B.p B.X c / (B.c * T B.J) * _ - _
    ring

theorem weight_nonneg (c : Divisor B.Place) : 0 ≤ Squarefree.weight B.p c := by
  refine Finset.prod_nonneg fun i _ => ?_
  have h := B.prime_gt i
  cases c i
  · show (0:ℝ) ≤ 1
    norm_num
  · show (0:ℝ) ≤ 1/(B.p i - 1)
    exact one_div_nonneg.mpr (by linarith)

theorem cut_nonneg (c : Divisor B.Place) : 0 ≤ Squarefree.cut B.p B.X c := by
  rw [Squarefree.cut]
  split <;> norm_num

theorem cut_flip_le (j : B.Place) {c : Divisor B.Place} (hc : c j = false) :
    Squarefree.cut B.p B.X (flipAt B j c) ≤ Squarefree.cut B.p B.X c := by
  have hp := place_pos B j
  have hi := index_pos B c
  have hidx : index B.p (flipAt B j c) = B.p j * index B.p c := index_flip B j hc
  simp only [Squarefree.cut]
  by_cases hflip : index B.p (flipAt B j c) ≤ B.X
  · have hle : index B.p c ≤ B.X := by
      refine le_trans ?_ hflip
      rw [hidx]
      nlinarith [B.prime_gt j]
    rw [if_pos hflip, if_pos hle]
  · rw [if_neg hflip]
    split <;> norm_num

/-- The common indices divisible by one prime carry at most a
`1/(p-1)` share of the total mass. -/
theorem mass_with_prime (j : B.Place) :
    (∑ c : Divisor B.Place, if c j then
        Squarefree.weight B.p c * Squarefree.cut B.p B.X c else 0) ≤
      1/(B.p j - 1) *
        ∑ c : Divisor B.Place, Squarefree.weight B.p c * Squarefree.cut B.p B.X c := by
  have hp1 : (0:ℝ) < B.p j - 1 := by linarith [B.prime_gt j]
  rw [sum_flip, Finset.mul_sum]
  refine sum_le_sum fun c _ => ?_
  cases hc : c j
  · rw [if_neg (by simp [hc]), weight_flip B j hc]
    calc 1/(B.p j - 1) * Squarefree.weight B.p c * Squarefree.cut B.p B.X (flipAt B j c)
        ≤ 1/(B.p j - 1) * Squarefree.weight B.p c * Squarefree.cut B.p B.X c :=
          mul_le_mul_of_nonneg_left (cut_flip_le B j hc)
            (mul_nonneg (one_div_nonneg.mpr hp1.le) (weight_nonneg B c))
      _ = 1/(B.p j - 1) * (Squarefree.weight B.p c * Squarefree.cut B.p B.X c) := by ring
  · rw [if_pos (by simp [hc])]
    exact mul_nonneg (one_div_nonneg.mpr hp1.le)
      (mul_nonneg (weight_nonneg B c) (cut_nonneg B c))

/-- Total mass of the common squarefree measure. -/
def totalMass : ℝ :=
  ∑ c : Divisor B.Place, Squarefree.weight B.p c * Squarefree.cut B.p B.X c / (B.c * T B.J)

theorem totalMass_eq : totalMass B = ∑ c : Divisor B.Place, (commonAtoms B).w c := rfl

theorem totalMass_inv : totalMass B =
    (∑ c : Divisor B.Place, Squarefree.weight B.p c * Squarefree.cut B.p B.X c) *
      (B.c * T B.J)⁻¹ := by
  rw [totalMass, Finset.sum_mul]
  exact sum_congr rfl fun c _ => by rw [div_eq_mul_inv]

/-- The correction is at most a `1/(p-1)` share of the total mass. -/
theorem corr_le (hBc : 0 < B.c * T B.J) {g : ℝ → ℝ} {G : ℝ} (hG : ∀ x, |g x| ≤ G)
    (u : ℝ) (j : B.Place) :
    |corrAt B g u j| ≤ G * (1/(B.p j - 1)) * totalMass B := by
  have hp1 : (0:ℝ) < B.p j - 1 := by linarith [B.prime_gt j]
  have hG0 : 0 ≤ G := le_trans (abs_nonneg _) (hG 0)
  have hinv : (0:ℝ) ≤ (B.c * T B.J)⁻¹ := inv_nonneg.mpr hBc.le
  have key : |corrAt B g u j| ≤ G * ((∑ c : Divisor B.Place, if c j then
      Squarefree.weight B.p c * Squarefree.cut B.p B.X c else 0) * (B.c * T B.J)⁻¹) := by
    rw [corrAt, Finset.sum_mul, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
    cases hc : c j
    · simp [hc]
    · rw [if_pos (by simp [hc]), if_pos (by simp [hc]), abs_mul,
        abs_of_nonneg (div_nonneg (mul_nonneg (weight_nonneg B c) (cut_nonneg B c)) hBc.le),
        div_eq_mul_inv, mul_comm G]
      exact mul_le_mul_of_nonneg_left (hG _)
        (mul_nonneg (mul_nonneg (weight_nonneg B c) (cut_nonneg B c)) hinv)
  refine key.trans ?_
  rw [totalMass_inv]
  calc G * ((∑ c : Divisor B.Place, if c j then
          Squarefree.weight B.p c * Squarefree.cut B.p B.X c else 0) * (B.c * T B.J)⁻¹)
      ≤ G * ((1/(B.p j - 1) *
          ∑ c : Divisor B.Place, Squarefree.weight B.p c * Squarefree.cut B.p B.X c) *
          (B.c * T B.J)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mass_with_prime B j) hinv) hG0
    _ = G * (1/(B.p j - 1)) *
          ((∑ c : Divisor B.Place, Squarefree.weight B.p c * Squarefree.cut B.p B.X c) *
            (B.c * T B.J)⁻¹) := by ring

theorem place_two (j : B.Place) : (2:ℝ) ≤ B.p j := by
  have h : 1 < ((j.val : ℕ) : ℝ) := B.prime_gt j
  have h' : 1 < (j.val : ℕ) := by exact_mod_cast h
  have h2 : 2 ≤ (j.val : ℕ) := h'
  show (2:ℝ) ≤ ((j.val : ℕ) : ℝ)
  exact_mod_cast h2

theorem prime_w_nonneg (j : B.Place) : 0 ≤ (primeAtoms B).w j := by
  have h2 := place_two B j
  have hT := T_positive B.J
  show 0 ≤ log (B.p j) / T B.J / (B.p j - 1)
  exact div_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hT.le) (by linarith)

/-- At a prime below the splitting point the share is at most
`log Z / T`. -/
theorem share_small {Z : ℝ} (j : B.Place) (hj : B.p j ≤ Z) :
    (primeAtoms B).w j * (1/(B.p j - 1)) ≤ log Z / T B.J := by
  have h2 := place_two B j
  have hT := T_positive B.J
  have hlog : log (B.p j) ≤ log Z := Real.log_le_log (by linarith) hj
  have hlog0 : 0 ≤ log (B.p j) := Real.log_nonneg (by linarith)
  have hd1 : (1:ℝ) ≤ B.p j - 1 := by linarith
  have e : (primeAtoms B).w j * (1/(B.p j - 1))
      = (log (B.p j) / T B.J) * ((1/(B.p j - 1)) * (1/(B.p j - 1))) := by
    show log (B.p j) / T B.J / (B.p j - 1) * (1/(B.p j - 1)) = _
    rw [div_eq_mul_one_div (log (B.p j) / T B.J) (B.p j - 1), mul_assoc]
  rw [e]
  have h1 : (1/(B.p j - 1)) * (1/(B.p j - 1)) ≤ 1 := by
    have hone : (1:ℝ)/(B.p j - 1) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    nlinarith [one_div_nonneg.mpr (show (0:ℝ) ≤ B.p j - 1 by linarith)]
  calc (log (B.p j) / T B.J) * ((1/(B.p j - 1)) * (1/(B.p j - 1)))
      ≤ (log (B.p j) / T B.J) * 1 :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg hlog0 hT.le)
    _ = log (B.p j) / T B.J := mul_one _
    _ ≤ log Z / T B.J := by
        simp only [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hlog (inv_nonneg.mpr hT.le)

/-- Above the splitting point the share is controlled by the mass. -/
theorem share_large {Z : ℝ} (hZ : 2 ≤ Z) (j : B.Place) (hj : ¬ (B.p j ≤ Z)) :
    (primeAtoms B).w j * (1/(B.p j - 1)) ≤ (primeAtoms B).w j * (1/(Z - 1)) := by
  refine mul_le_mul_of_nonneg_left ?_ (prime_w_nonneg B j)
  have hgt := not_le.mp hj
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem place_card_le (N : ℕ) :
    (Finset.univ.filter (fun j : B.Place => B.p j ≤ (N:ℝ))).card ≤ N + 1 := by
  have h : (Finset.univ.filter (fun j : B.Place => B.p j ≤ (N:ℝ))).card
      ≤ (Finset.range (N+1)).card := by
    refine Finset.card_le_card_of_injOn (fun j : B.Place => j.val) (fun j hj => ?_)
      (fun a _ b _ hab => Subtype.ext hab)
    refine Finset.mem_range.mpr ?_
    have h1 : ((j.val : ℕ) : ℝ) ≤ (N:ℝ) := (Finset.mem_filter.mp hj).2
    have h2 : j.val ≤ N := by exact_mod_cast h1
    exact Nat.lt_succ_of_le h2
  simpa using h

/-- Splitting the prime measure at `Z`: the total share of `1/(p-1)` is
bounded by the small primes, counted crudely, plus a `1/(Z-1)` fraction
of the mass. -/
theorem share_sum_le {Z Mm : ℝ} (hZ : 2 ≤ Z) (N : ℕ) (hN : (N:ℝ) = Z)
    (hmass : ∑ j : B.Place, (primeAtoms B).w j ≤ Mm) :
    (∑ j : B.Place, (primeAtoms B).w j * (1/(B.p j - 1))) ≤
      ((N:ℝ) + 1) * (log Z / T B.J) + Mm * (1/(Z - 1)) := by
  have hT := T_positive B.J
  have hZ1 : (0:ℝ) < Z - 1 := by linarith
  have hlogZ : 0 ≤ log Z := Real.log_nonneg (by linarith)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : B.Place => B.p j ≤ Z)]
  refine add_le_add ?_ ?_
  · refine (Finset.sum_le_card_nsmul _ _ (log Z / T B.J) fun j hj =>
      share_small B j (Finset.mem_filter.mp hj).2).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hlogZ hT.le)
    have := place_card_le B N
    rw [hN] at this
    exact_mod_cast this
  · refine (Finset.sum_le_sum fun j hj =>
      share_large B hZ j (Finset.mem_filter.mp hj).2).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hmass) (one_div_nonneg.mpr hZ1.le)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun j _ _ => prime_w_nonneg B j

theorem T_tendsto (J : ℕ → Instance) (hw : Tendsto (fun k => K (J k)) atTop atTop) :
    Tendsto (fun k => T (J k)) atTop atTop := by
  apply tendsto_log_atTop.comp
  exact tendsto_atTop_mono (fun k => le_mul_of_one_le_right
    (zero_lt_one.trans (weight_gt (J k))).le (TraceError.conductor_ge (J k).D)) hw

variable (J : ℕ → Instance) (P : Finset ℕ) {a δ M : ℝ}
    (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hd : 0 ≤ δ) (hm : 0 < M) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)

include E hd hm hw hq in
/-- The total `1/(p-1)` share of the prime measure tends to zero: split
at a fixed point, bound the small primes crudely and the rest by the
mass. -/
theorem share_tendsto (ha : 0 < a) :
    Tendsto (fun k => ∑ j : (boxAt (J k) P a).Place,
        (primeAtoms (boxAt (J k) P a)).w j * (1/((boxAt (J k) P a).p j - 1)))
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2*(a+1)/ε + 3)
  have hpos : (0:ℝ) < 2*(a+1)/ε := by positivity
  have hN2 : (2:ℝ) ≤ (N:ℝ) := by linarith
  have hlogN : 0 < log (N:ℝ) := Real.log_pos (by linarith)
  have hNε : (a+1) * (1/((N:ℝ) - 1)) < ε/2 := by
    have key : 2*(a+1) < ((N:ℝ) - 3) * ε :=
      (div_lt_iff₀ hε).mp (show 2*(a+1)/ε < (N:ℝ) - 3 by linarith)
    rw [mul_one_div, div_lt_iff₀ (by linarith)]
    nlinarith
  have hmass := (prime_regular J P a E hd hm hw hq).mass ha
  have hTev := (T_tendsto J hw).eventually_gt_atTop (2*((N:ℝ)+1)*log (N:ℝ)/ε)
  filter_upwards [hmass, hTev] with k hk hTk
  have hsum := share_sum_le (boxAt (J k) P a) hN2 N rfl hk
  rw [boxAt_J] at hsum
  have hTpos := T_positive (J k)
  have h1 : ((N:ℝ)+1) * (log (N:ℝ) / T (J k)) < ε/2 := by
    rw [← mul_div_assoc, div_lt_iff₀ hTpos]
    have h2 : 2*((N:ℝ)+1)*log (N:ℝ) < T (J k) * ε := (div_lt_iff₀ hε).mp hTk
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun j _ =>
    mul_nonneg (prime_w_nonneg _ j)
      (one_div_nonneg.mpr (by linarith [place_two (boxAt (J k) P a) j])))]
  linarith [hsum, h1, hNε]

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
