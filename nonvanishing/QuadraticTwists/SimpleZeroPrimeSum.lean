import QuadraticTwists.SimpleZeroExpansion

/-! §21.1, the coefficients of (21.4).

At order one, `single_first` leaves a sum over single primes `p` of
`l_p/(p-1)` against the common squarefree sum restricted to indices
divisible by `p`, with `p` removed from the `1/φ` weight.  That inner sum
is reindexed by the involution inserting or deleting `p`, which turns it
into the common sum with the profile evaluated at the shifted argument,
and the limit follows; the identities are exact.

At order `n` the same coefficient is reached without any derivative:
`singleMoment` is by definition a sum of `coordLog (ix d)^n`, which
splits over tuples of prime places, and the squarefree transform
factorizes place by place.  `moment_exact` is the resulting exact `n`-th
coefficient, and `prime_power_limit` supplies the analytic input for
every multiplicity. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve Filter Topology Finset Real Squarefree Typical HarmonicBox
open scoped Classical ContDiff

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

theorem prime_w_eq (j : B.Place) :
    (primeAtoms B).w j = coordLog B.J j.val / (B.p j - 1) := rfl

/-- `single_first` with the prime weight and the normalization separated. -/
theorem first_divided (w : ℝ → ℝ) :
    singleMoment B w 1 = -(∑ j : B.Place, (primeAtoms B).w j *
      ((∑ d : Divisor B.Place, if d j then
          Squarefree.weight B.p (fun i => d i && !decide (i = j)) * profileOf B w d else 0)
        / (B.c * T B.J))) := by
  rw [single_first, Finset.sum_div]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [prime_w_eq, mul_div_assoc]
  rfl

/-- The first coefficient of (21.4) as a nested evaluation minus a
correction. -/
theorem first_split (I : Instance) (Q : Finset ℕ) {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg : Rank.Test a g) :
    singleMoment (boxAt I Q a) (extension a g) 1 =
      -((primeAtoms (boxAt I Q a)).eval
          (fun s => (commonAtoms (boxAt I Q a)).eval (fun x => g (s + x))))
        + ∑ j : (boxAt I Q a).Place, (primeAtoms (boxAt I Q a)).w j *
            corrAt (boxAt I Q a) g (coordLog I j.val) j := by
  have hE : (primeAtoms (boxAt I Q a)).eval
      (fun s => (commonAtoms (boxAt I Q a)).eval (fun x => g (s + x)))
      = ∑ j : (boxAt I Q a).Place, (primeAtoms (boxAt I Q a)).w j *
          (commonAtoms (boxAt I Q a)).eval (fun x => g (coordLog I j.val + x)) := rfl
  have hsum : ∀ j : (boxAt I Q a).Place,
      (primeAtoms (boxAt I Q a)).w j *
        ((∑ d : Divisor (boxAt I Q a).Place, if d j then
            Squarefree.weight (boxAt I Q a).p (fun i => d i && !decide (i = j)) *
              profileOf (boxAt I Q a) (extension a g) d else 0)
          / ((boxAt I Q a).c * T (boxAt I Q a).J))
      = (primeAtoms (boxAt I Q a)).w j *
        ((commonAtoms (boxAt I Q a)).eval (fun x => g (coordLog I j.val + x))
          - corrAt (boxAt I Q a) g (coordLog I j.val) j) := by
    intro j
    congr 1
    rw [inner_shifted I Q ha hg j]
    exact inner_div (boxAt I Q a) g (coordLog I j.val) j
  rw [first_divided, sum_congr rfl fun j _ => hsum j, hE]
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib]
  ring

/-- The value of the order one source coefficient. -/
theorem source_one (a : ℝ) (g : ℝ → ℝ) :
    DiffTrace.sourceTest a g 1 = -∫ x in (0:ℝ)..a, Rank.J a g x := by
  rw [DiffTrace.sourceTest, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x _ => ?_
  norm_num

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

/-- Shifting the window: because the test vanishes above a point below
`a`, the integral of the shifted test over `[0,a]` is `J a g` at the
shift. -/
theorem shift_integral {a : ℝ} {g : ℝ → ℝ} (hg : Rank.Test a g) {s : ℝ} (hs : 0 ≤ s) :
    (∫ y in (0:ℝ)..a, g (s + y)) = Rank.J a g s := by
  obtain ⟨hsm, c, hc, hz⟩ := hg
  have hcont : Continuous g := hsm.continuous
  rw [intervalIntegral.integral_comp_add_left g s, add_zero, Rank.J,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable s a) (hcont.intervalIntegrable a (s+a))]
  have hzero : (∫ u in a..(s+a), g u) = 0 := by
    have hcg : ∀ u ∈ Set.uIcc a (s+a), g u = (0:ℝ) := by
      intro u hu
      rw [Set.uIcc_of_le (by linarith)] at hu
      exact hz u (le_trans hc.le hu.1)
    rw [intervalIntegral.integral_congr hcg, intervalIntegral.integral_zero]
  rw [hzero, add_zero]

theorem log_index_nonneg (c : Divisor B.Place) : 0 ≤ log (index B.p c) / T B.J :=
  div_nonneg (Real.log_nonneg (ix_one B c)) (T_positive B.J).le

/-- A test of `Rank.Test` type is bounded on the half line. -/
theorem test_bound {a : ℝ} {g : ℝ → ℝ} (hg : Rank.Test a g) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ x, 0 ≤ x → |g x| ≤ G := by
  obtain ⟨hsm, c, hc, hz⟩ := hg
  obtain ⟨G, hG⟩ := (isCompact_Icc (a := (0:ℝ)) (b := c)).exists_bound_of_continuousOn
    hsm.continuous.continuousOn
  refine ⟨max G 0, le_max_right _ _, fun x hx => ?_⟩
  by_cases hxc : x ≤ c
  · exact le_trans (hG x ⟨hx, hxc⟩) (le_max_left _ _)
  · rw [hz x (le_of_not_le hxc)]
    simp [le_max_right G 0]

theorem Bc_nonneg : 0 ≤ B.c * T B.J :=
  mul_nonneg (PrimeSum.c_bounds B).1 (T_positive B.J).le

/-- The correction bound, with the test bounded only on the half line. -/
theorem corr_le_half {g : ℝ → ℝ} {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ x, 0 ≤ x → |g x| ≤ G) {u : ℝ} (hu : 0 ≤ u) (j : B.Place) :
    |corrAt B g u j| ≤ G * (1/(B.p j - 1)) * totalMass B := by
  have hBc : (0:ℝ) ≤ B.c * T B.J := Bc_nonneg B
  have hp1 : (0:ℝ) < B.p j - 1 := by linarith [B.prime_gt j]
  have hinv : (0:ℝ) ≤ (B.c * T B.J)⁻¹ := inv_nonneg.mpr hBc
  have key : |corrAt B g u j| ≤ G * ((∑ c : Divisor B.Place, if c j then
      Squarefree.weight B.p c * Squarefree.cut B.p B.X c else 0) * (B.c * T B.J)⁻¹) := by
    rw [corrAt, Finset.sum_mul, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
    cases hc : c j
    · simp [hc]
    · rw [if_pos (by simp [hc]), if_pos (by simp [hc]), abs_mul,
        abs_of_nonneg (div_nonneg (mul_nonneg (weight_nonneg B c) (cut_nonneg B c)) hBc),
        div_eq_mul_inv, mul_comm G]
      exact mul_le_mul_of_nonneg_left (hG _ (by linarith [log_index_nonneg B c]))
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

include E hp hd hm hw hq in
/-- The inner evaluation against the common measure approaches `J a g`
uniformly in the shift. -/
theorem inner_uniform (ha : 0 < a) {g : ℝ → ℝ} (hg : Rank.Test a g) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ s ∈ Set.Icc 0 a,
      |(commonAtoms (boxAt (J k) P a)).eval (fun x => g (s + x)) - Rank.J a g s| ≤ ε := by
  have hsm := hg.1
  obtain ⟨hd1, hd2⟩ := contDiff_infty_iff_deriv.mp hsm
  have hder : ∀ x t : ℝ, HasDerivAt (fun y => g (x + y)) (deriv g (x + t)) t := by
    intro x t
    have h1 : HasDerivAt g (deriv g (x+t)) (x+t) := (hd1 (x+t)).hasDerivAt
    simpa using h1.comp t ((hasDerivAt_id t).const_add x)
  have hu := (common_regular J P a E hp hd hm hw hq).uniform ha
    (f := fun s y => g (s + y)) (g := fun s y => deriv g (s + y)) hder
    (hsm.continuous.comp (continuous_fst.add continuous_snd))
    (hd2.continuous.comp (continuous_fst.add continuous_snd)) ε hε
  filter_upwards [hu] with k hk s hs
  rw [← shift_integral hg hs.1]
  exact hk s hs

include E hp hd hm hw hq in
/-- The nested evaluation converges to the double window integral. -/
theorem nested_limit (ha : 0 < a) {g : ℝ → ℝ} (hg : Rank.Test a g) :
    Tendsto (fun k => (primeAtoms (boxAt (J k) P a)).eval
        (fun s => (commonAtoms (boxAt (J k) P a)).eval (fun x => g (s + x))))
      atTop (𝓝 (∫ t in (0:ℝ)..a, Rank.J a g t)) := by
  have ha1 : (0:ℝ) < a + 1 := by linarith
  have hreg := prime_regular J P a E hd hm hw hq
  have hdiff : Tendsto (fun k => (primeAtoms (boxAt (J k) P a)).eval
      (fun s => (commonAtoms (boxAt (J k) P a)).eval (fun x => g (s + x))) -
      (primeAtoms (boxAt (J k) P a)).eval (Rank.J a g)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have he0 : 0 < ε/(2*(a+1)) := by positivity
    filter_upwards [inner_uniform J P E hp hd hm hw hq ha hg _ he0, hreg.mass ha] with k hk hmass
    rw [Real.dist_eq, sub_zero]
    refine lt_of_le_of_lt (Atoms.perturb (hreg.1 k) hmass he0.le hk) ?_
    rw [mul_div_assoc']
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hfix := hreg.fixed ha (Rank.j_smooth hg.1 a)
  simpa using hdiff.add hfix

include E hp hd hm hw hq in
/-- The coprimality correction vanishes in the limit. -/
theorem corr_tendsto (ha : 0 < a) {g : ℝ → ℝ} (hg : Rank.Test a g) :
    Tendsto (fun k => ∑ j : (boxAt (J k) P a).Place,
        (primeAtoms (boxAt (J k) P a)).w j *
          corrAt (boxAt (J k) P a) g (coordLog (J k) j.val) j) atTop (𝓝 0) := by
  obtain ⟨G, hG0, hG⟩ := test_bound hg
  have hlim : Tendsto (fun k => G * (a+1) * ∑ j : (boxAt (J k) P a).Place,
      (primeAtoms (boxAt (J k) P a)).w j * (1/((boxAt (J k) P a).p j - 1)))
      atTop (𝓝 0) := by
    simpa using (share_tendsto J P E hd hm hw hq ha).const_mul (G*(a+1))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [(common_regular J P a E hp hd hm hw hq).mass ha] with k hmass
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  have h2 := place_two (boxAt (J k) P a) j
  have hp1 : (0:ℝ) < (boxAt (J k) P a).p j - 1 := by linarith
  have hu : (0:ℝ) ≤ coordLog (J k) j.val := by
    show (0:ℝ) ≤ log ((boxAt (J k) P a).p j) / T (J k)
    exact div_nonneg (Real.log_nonneg (by linarith)) (T_positive (J k)).le
  have hmt : totalMass (boxAt (J k) P a) ≤ a + 1 := by
    rw [totalMass_eq]; exact hmass
  have hc2 : |corrAt (boxAt (J k) P a) g (coordLog (J k) j.val) j|
      ≤ G * (1/((boxAt (J k) P a).p j - 1)) * (a+1) :=
    (corr_le_half (boxAt (J k) P a) hG0 hG hu j).trans
      (mul_le_mul_of_nonneg_left hmt (mul_nonneg hG0 (one_div_nonneg.mpr hp1.le)))
  rw [abs_mul, abs_of_nonneg (prime_w_nonneg _ j)]
  calc (primeAtoms (boxAt (J k) P a)).w j *
        |corrAt (boxAt (J k) P a) g (coordLog (J k) j.val) j|
      ≤ (primeAtoms (boxAt (J k) P a)).w j *
        (G * (1/((boxAt (J k) P a).p j - 1)) * (a+1)) :=
        mul_le_mul_of_nonneg_left hc2 (prime_w_nonneg _ j)
    _ = G * (a+1) * ((primeAtoms (boxAt (J k) P a)).w j *
        (1/((boxAt (J k) P a).p j - 1))) := by ring

include E hp hd hm hw hq in
/-- The first Taylor coefficient of (21.4) converges to the first source
coefficient: Theorem 21.1's order one input. -/
theorem first_coefficient_one (ha : 0 < a) {g : ℝ → ℝ} (hg : Rank.Test a g) :
    Tendsto (fun k => singleMoment (boxAt (J k) P a) (extension a g) 1) atTop
      (𝓝 (DiffTrace.sourceTest a g 1)) := by
  have h := ((nested_limit J P E hp hd hm hw hq ha hg).neg).add
    (corr_tendsto J P E hp hd hm hw hq ha hg)
  rw [add_zero] at h
  rw [source_one]
  exact h.congr fun k => (first_split (J k) P ha hg).symm

/-- A power of a finite sum expanded over tuples. -/
theorem sum_pow_tuples {ι : Type} [Fintype ι] (f : ι → ℝ) (n : ℕ) :
    (∑ j, f j)^n = ∑ t : Fin n → ι, ∏ i, f (t i) := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset ι)) (fun _ (j : ι) => f j)
  simpa [Finset.prod_const, Fintype.piFinset_univ] using h

/-- The logarithm of a squarefree index splits over its prime places. -/
theorem coordLog_ix (d : Divisor B.Place) :
    coordLog B.J (ix B d) = ∑ j : B.Place, if d j then coordLog B.J j.val else 0 := by
  rw [coordLog, ix_cast, Squarefree.index,
    Real.log_prod _ _ (fun j _ => by
      cases hj : d j
      · simp [hj]
      · simp only [hj, if_true]
        exact (place_pos B j).ne'),
    Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  cases hj : d j
  · simp [hj]
  · simp only [hj, if_true, coordLog]
    rfl

/-- The `n`-th coefficient of (21.4) expanded over `n`-tuples of prime
places: the entry point for the coefficients of order two and above. -/
theorem moment_tuples (w : ℝ → ℝ) (n : ℕ) :
    singleMoment B w n = ∑ t : Fin n → B.Place, ∑ d : Divisor B.Place,
      firstWeight B w d * ∏ i, (if d (t i) then coordLog B.J (t i).val else 0) := by
  rw [singleMoment, Finset.sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [coordLog_ix, sum_pow_tuples, Finset.mul_sum]

/-- The square of the character factor at a squarefree index is itself a
local product. -/
theorem alpha_sq (m : Divisor B.Place) :
    alpha B.J.D (ix B m)^2 = ∏ j : B.Place, if m j then 1/B.p j else 1 := by
  have h := single_product B 0 m univ
  simp only [SharpDiagonal.num_univ, z_zero, mul_one] at h
  exact h

/-- How often a place occurs in a tuple. -/
def mult {n : ℕ} (t : Fin n → B.Place) (j : B.Place) : ℕ :=
  (univ.filter (fun i => t i = j)).card

/-- The tuple factor of `moment_tuples` is local in the places. -/
theorem tuple_local {n : ℕ} (t : Fin n → B.Place) (m : Divisor B.Place) :
    (∏ i, if m (t i) then coordLog B.J (t i).val else 0) =
      ∏ j : B.Place, (if m j then coordLog B.J j.val ^ mult B t j
        else if mult B t j = 0 then 1 else 0) := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := t) (fun i _ => mem_univ (t i))]
  refine prod_congr rfl fun j _ => ?_
  rw [Finset.prod_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2] :
    ∀ i ∈ univ.filter (fun i => t i = j),
      (if m (t i) then coordLog B.J (t i).val else 0)
        = (if m j then coordLog B.J j.val else 0)),
    Finset.prod_const, ← mult]
  cases hm : m j
  · by_cases hc : mult B t j = 0
    · simp [hm, hc]
    · simp [hm, hc, zero_pow hc]
  · simp [hm]

/-- The local factor the tuple contributes at one place. -/
def tupleF {n : ℕ} (t : Fin n → B.Place) (j : B.Place) (b : Bool) : ℝ :=
  (if b then 1/B.p j else 1) *
    (if b then coordLog B.J j.val ^ mult B t j else if mult B t j = 0 then 1 else 0)

/-- The two term local sum left after `Squarefree.separable`. -/
def localFactor {n : ℕ} (t : Fin n → B.Place) (j : B.Place) (b : Bool) : ℝ :=
  ∑ a : Bool, Squarefree.inv (B.p j) a b * tupleF B t j a

theorem tensorG {n : ℕ} (t : Fin n → B.Place) (m : Divisor B.Place) :
    alpha B.J.D (ix B m)^2 * ∏ i, (if m (t i) then coordLog B.J (t i).val else 0)
      = ∏ j : B.Place, tupleF B t j (m j) := by
  rw [alpha_sq, tuple_local, ← Finset.prod_mul_distrib]
  rfl

theorem applyTo_transpose (A : B.Place → Squarefree.Block) (G : Divisor B.Place → ℝ)
    (d : Divisor B.Place) :
    (∑ m : Divisor B.Place, Squarefree.tensor A m d * G m)
      = Squarefree.applyTo (fun i => Squarefree.transpose (A i)) G d := rfl

/-- The tuple sum of `moment_tuples` factorizes over the places. -/
theorem moment_separable (w : ℝ → ℝ) {n : ℕ} (t : Fin n → B.Place) :
    (∑ m : Divisor B.Place, firstWeight B w m *
        ∏ i, (if m (t i) then coordLog B.J (t i).val else 0)) =
      (∑ d : Divisor B.Place, profileOf B w d *
        ∏ j : B.Place, localFactor B t j (d j)) / (B.c * T B.J) := by
  have key : ∀ m : Divisor B.Place, firstWeight B w m *
      (∏ i, if m (t i) then coordLog B.J (t i).val else 0)
      = (Squarefree.coeff B.p (profileOf B w) m * ∏ j : B.Place, tupleF B t j (m j))
        / (B.c * T B.J) := by
    intro m
    rw [firstWeight, ← tensorG B t m]
    show _ = _ / (factor B.J B.P * T B.J)
    ring
  have step : ∀ d : Divisor B.Place,
      (∑ m : Divisor B.Place, Squarefree.tensor (fun i => Squarefree.inv (B.p i)) m d *
        ∏ j : B.Place, tupleF B t j (m j))
      = ∏ j : B.Place, localFactor B t j (d j) := by
    intro d
    rw [applyTo_transpose, Squarefree.separable]
    rfl
  rw [sum_congr rfl fun m _ => key m, ← Finset.sum_div]
  congr 1
  calc (∑ m : Divisor B.Place, Squarefree.coeff B.p (profileOf B w) m *
        ∏ j : B.Place, tupleF B t j (m j))
      = ∑ m : Divisor B.Place, ∑ d : Divisor B.Place,
          Squarefree.tensor (fun i => Squarefree.inv (B.p i)) m d * profileOf B w d *
            ∏ j : B.Place, tupleF B t j (m j) := by
        refine sum_congr rfl fun m _ => ?_
        show Squarefree.applyTo (fun i => Squarefree.inv (B.p i)) (profileOf B w) m * _ = _
        rw [Squarefree.applyTo, Finset.sum_mul]
    _ = ∑ d : Divisor B.Place, profileOf B w d *
          ∑ m : Divisor B.Place, Squarefree.tensor (fun i => Squarefree.inv (B.p i)) m d *
            ∏ j : B.Place, tupleF B t j (m j) := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        exact sum_congr rfl fun m _ => by ring
    _ = ∑ d : Divisor B.Place, profileOf B w d * ∏ j : B.Place, localFactor B t j (d j) :=
        sum_congr rfl fun d _ => by rw [step d]

theorem place_sub_ne (j : B.Place) : B.p j - 1 ≠ 0 := by
  have := B.prime_gt j
  intro h
  rw [sub_eq_zero] at h
  linarith

theorem place_sub_ne' (j : B.Place) : -1 + B.p j ≠ 0 := by
  have := B.prime_gt j
  intro h
  linarith

/-- At a place outside the tuple's support the local factor is the
ordinary squarefree mass. -/
theorem localFactor_out {n : ℕ} (t : Fin n → B.Place) (j : B.Place) (hc : mult B t j = 0)
    (b : Bool) : localFactor B t j b = Squarefree.mass (B.p j) b := by
  have hp : B.p j ≠ 0 := (place_pos B j).ne'
  have hpp : B.p j * (B.p j)⁻¹ = 1 := mul_inv_cancel₀ hp
  cases b <;>
    simp only [localFactor, tupleF, hc, Squarefree.inv, Squarefree.mass, Fintype.sum_bool,
      Bool.false_eq_true, reduceIte, pow_zero, mul_one, zero_mul, one_mul, add_zero, zero_add]
  linear_combination (-(B.p j - 1)⁻¹) * hpp

/-- At a place inside the tuple's support the local factor carries the
sign of the manuscript's `-1/(p-1)`. -/
theorem localFactor_in {n : ℕ} (t : Fin n → B.Place) (j : B.Place) (hc : mult B t j ≠ 0)
    (b : Bool) :
    localFactor B t j b =
      if b then -(coordLog B.J j.val ^ mult B t j / (B.p j - 1)) else 0 := by
  have hp : B.p j ≠ 0 := (place_pos B j).ne'
  have hp1 : B.p j - 1 ≠ 0 := place_sub_ne B j
  have hp2 : -1 + B.p j ≠ 0 := place_sub_ne' B j
  cases b <;>
    simp only [localFactor, tupleF, hc, Squarefree.inv, Fintype.sum_bool, if_true, if_false,
      if_neg hc]
  all_goals field_simp
  all_goals ring

/-- The product of the local factors splits into the tuple's support and
the ordinary squarefree weight on the complement. -/
theorem localFactor_prod {n : ℕ} (t : Fin n → B.Place) (d : Divisor B.Place) :
    (∏ j : B.Place, localFactor B t j (d j)) =
      (∏ j : B.Place, if mult B t j = 0 then 1 else
          (if d j then -(coordLog B.J j.val ^ mult B t j / (B.p j - 1)) else 0)) *
        Squarefree.weight B.p (fun j => d j && decide (mult B t j = 0)) := by
  rw [Squarefree.weight, ← Finset.prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases hc : mult B t j = 0
  · rw [if_pos hc, one_mul, localFactor_out B t j hc]
    simp [hc]
  · rw [if_neg hc, localFactor_in B t j hc]
    simp [hc, Squarefree.mass]

/-- The exact `n`-th Taylor coefficient of (21.4): a sum over `n`-tuples
of prime places of a gated divisor sum, with the sign and the factors
`l_p^{c_p}/(p-1)` on the tuple's support and the ordinary squarefree
weight off it. -/
theorem moment_exact (w : ℝ → ℝ) (n : ℕ) :
    singleMoment B w n = ∑ t : Fin n → B.Place,
      (∑ d : Divisor B.Place, profileOf B w d *
        ((∏ j : B.Place, if mult B t j = 0 then 1 else
            (if d j then -(coordLog B.J j.val ^ mult B t j / (B.p j - 1)) else 0)) *
          Squarefree.weight B.p (fun j => d j && decide (mult B t j = 0))))
        / (B.c * T B.J) := by
  rw [moment_tuples]
  refine sum_congr rfl fun t _ => ?_
  rw [moment_separable]
  congr 1
  exact sum_congr rfl fun d _ => by rw [localFactor_prod]

include E hd hm hw hq in
/-- The prime measures of weight `l_p^(m+1)/(p-1)` converge against a
smooth test to `∫₀ᵃ t^m f`: no new regular family is needed, since they
are the measure of `primeAtoms` tested against `x^m f x`. -/
theorem prime_power_limit (ha : 0 < a) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    Tendsto (fun k => ∑ j : (boxAt (J k) P a).Place,
        coordLog (J k) j.val ^ (m+1) / ((boxAt (J k) P a).p j - 1) *
          f (coordLog (J k) j.val))
      atTop (𝓝 (∫ t in (0:ℝ)..a, t^m * f t)) := by
  have hsm : ContDiff ℝ ∞ (fun x : ℝ => x^m * f x) :=
    ((contDiff_id : ContDiff ℝ ∞ fun x : ℝ => x).pow m).mul hf
  have hlim := (prime_regular J P a E hd hm hw hq).fixed ha hsm
  refine hlim.congr fun k => ?_
  rw [Atoms.eval]
  refine sum_congr rfl fun j _ => ?_
  show coordLog (J k) j.val / ((boxAt (J k) P a).p j - 1) *
      (coordLog (J k) j.val ^ m * f (coordLog (J k) j.val)) = _
  rw [pow_succ]
  ring

/-- Insert or delete a whole set of primes from a squarefree index. -/
def flipSet (S : Finset B.Place) (d : Divisor B.Place) : Divisor B.Place :=
  fun i => if i ∈ S then !d i else d i

theorem flipSet_mem {S : Finset B.Place} {i : B.Place} (h : i ∈ S) (d : Divisor B.Place) :
    flipSet B S d i = !d i := by rw [flipSet, if_pos h]

theorem flipSet_not_mem {S : Finset B.Place} {i : B.Place} (h : i ∉ S) (d : Divisor B.Place) :
    flipSet B S d i = d i := by rw [flipSet, if_neg h]

theorem flipSet_involutive (S : Finset B.Place) : Function.Involutive (flipSet B S) := by
  intro d
  funext i
  by_cases h : i ∈ S
  · rw [flipSet_mem B h, flipSet_mem B h, Bool.not_not]
  · rw [flipSet_not_mem B h, flipSet_not_mem B h]

/-- Reindexing the divisors containing a set of primes by those avoiding
it. -/
theorem sum_flipSet (S : Finset B.Place) (F : Divisor B.Place → ℝ) :
    (∑ d : Divisor B.Place, if ∀ j ∈ S, d j then F d else 0) =
      ∑ c : Divisor B.Place, if ∀ j ∈ S, ¬ c j then F (flipSet B S c) else 0 := by
  refine (Fintype.sum_bijective (flipSet B S) (flipSet_involutive B S).bijective
    (fun c => if ∀ j ∈ S, ¬ c j then F (flipSet B S c) else 0)
    (fun d => if ∀ j ∈ S, d j then F d else 0) fun c => ?_).symm
  have hiff : (∀ j ∈ S, ¬ c j) ↔ (∀ j ∈ S, flipSet B S c j) := by
    constructor
    · intro h j hj
      rw [flipSet_mem B hj]
      simpa using h j hj
    · intro h j hj hcj
      have h2 := h j hj
      rw [flipSet_mem B hj, hcj] at h2
      simp at h2
  exact if_congr hiff rfl rfl

/-- A local product after inserting a set of primes. -/
theorem prod_flipSet (S : Finset B.Place) (h : B.Place → Bool → ℝ) (h1 : ∀ i, h i false = 1)
    {c : Divisor B.Place} (hc : ∀ j ∈ S, c j = false) :
    (∏ i, h i (flipSet B S c i)) = (∏ j ∈ S, h j true) * ∏ i, h i (c i) := by
  rw [← Finset.prod_mul_prod_compl S (fun i => h i (flipSet B S c i)),
    ← Finset.prod_mul_prod_compl S (fun i => h i (c i))]
  have hS : (∏ i ∈ S, h i (flipSet B S c i)) = ∏ j ∈ S, h j true :=
    prod_congr rfl fun i hi => by rw [flipSet_mem B hi, hc i hi, Bool.not_false]
  have hS' : (∏ i ∈ S, h i (c i)) = 1 :=
    (prod_congr rfl fun i hi => by rw [hc i hi, h1 i]).trans (prod_const_one)
  have hC : (∏ i ∈ Sᶜ, h i (flipSet B S c i)) = ∏ i ∈ Sᶜ, h i (c i) :=
    prod_congr rfl fun i hi => by rw [flipSet_not_mem B (mem_compl.mp hi)]
  rw [hS, hS', hC, one_mul]

theorem index_flipSet (S : Finset B.Place) {c : Divisor B.Place} (hc : ∀ j ∈ S, c j = false) :
    index B.p (flipSet B S c) = (∏ j ∈ S, B.p j) * index B.p c :=
  prod_flipSet B S (fun i b => if b then B.p i else 1) (fun _ => rfl) hc

theorem weight_flipSet (S : Finset B.Place) {c : Divisor B.Place} (hc : ∀ j ∈ S, c j = false) :
    Squarefree.weight B.p (flipSet B S c)
      = (∏ j ∈ S, 1/(B.p j - 1)) * Squarefree.weight B.p c :=
  prod_flipSet B S (fun i b => Squarefree.mass (B.p i) b) (fun _ => rfl) hc

theorem one_le_prod_places (S : Finset B.Place) : (1:ℝ) ≤ ∏ j ∈ S, B.p j :=
  Finset.prod_induction _ (fun x => 1 ≤ x) (fun x y hx hy => by nlinarith) le_rfl
    (fun j _ => by linarith [place_two B j])

theorem log_index_flipSet (S : Finset B.Place) {c : Divisor B.Place}
    (hc : ∀ j ∈ S, c j = false) :
    (∑ j ∈ S, coordLog B.J j.val) + log (index B.p c) / T B.J
      = log (index B.p (flipSet B S c)) / T B.J := by
  have hprod : (0:ℝ) < ∏ j ∈ S, B.p j := lt_of_lt_of_le zero_lt_one (one_le_prod_places B S)
  rw [index_flipSet B S hc, Real.log_mul hprod.ne' (index_pos B c).ne', add_div]
  congr 1
  rw [Real.log_prod _ _ (fun j _ => (place_pos B j).ne'), Finset.sum_div]
  rfl

/-- The cutoff discrepancy of a multi-prime insertion is invisible to the
test: where the cutoff changes, the shifted argument exceeds `a`. -/
theorem cut_flipSet_profile {a : ℝ} {g : ℝ → ℝ} (hg : Rank.Test a g)
    (hX : log B.X = a * T B.J) (hX0 : 0 < B.X) (S : Finset B.Place)
    {c : Divisor B.Place} (hc : ∀ j ∈ S, c j = false) :
    Squarefree.cut B.p B.X (flipSet B S c) *
        g ((∑ j ∈ S, coordLog B.J j.val) + log (index B.p c) / T B.J)
      = Squarefree.cut B.p B.X c *
        g ((∑ j ∈ S, coordLog B.J j.val) + log (index B.p c) / T B.J) := by
  obtain ⟨hsm, c0, hc0, hz⟩ := hg
  have hT := T_positive B.J
  by_cases hle : index B.p (flipSet B S c) ≤ B.X
  · have hc' : index B.p c ≤ B.X := by
      refine le_trans ?_ hle
      rw [index_flipSet B S hc]
      nlinarith [one_le_prod_places B S, index_pos B c]
    simp only [Squarefree.cut, if_pos hle, if_pos hc']
  · have hgt : a < log (index B.p (flipSet B S c)) / T B.J := by
      rw [lt_div_iff₀ hT, ← hX]
      exact Real.log_lt_log hX0 (not_le.mp hle)
    have hzero : g ((∑ j ∈ S, coordLog B.J j.val) + log (index B.p c) / T B.J) = 0 := by
      rw [log_index_flipSet B S hc]
      exact hz _ (le_of_lt (lt_trans hc0 hgt))
    rw [hzero, mul_zero, mul_zero]

/-- The places a tuple actually touches. -/
def support {n : ℕ} (t : Fin n → B.Place) : Finset B.Place :=
  univ.filter (fun j => mult B t j ≠ 0)

theorem mem_support {n : ℕ} (t : Fin n → B.Place) (j : B.Place) :
    j ∈ support B t ↔ mult B t j ≠ 0 := by
  rw [support, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ j, h⟩⟩

/-- A product of gates is the gate of a product. -/
theorem prod_gate (S : Finset B.Place) (A : B.Place → ℝ) (d : Divisor B.Place) :
    (∏ j ∈ S, if d j then A j else 0) = if ∀ j ∈ S, d j then ∏ j ∈ S, A j else 0 := by
  by_cases h : ∀ j ∈ S, d j
  · rw [if_pos h]
    exact prod_congr rfl fun j hj => if_pos (h j hj)
  · rw [if_neg h]
    push_neg at h
    obtain ⟨j, hj, hdj⟩ := h
    exact Finset.prod_eq_zero hj (if_neg hdj)

/-- The local factors of `moment_exact` gate the divisor sum: they vanish
unless every place the tuple touches divides the index, and there they
contribute the prime factor of the coefficient. -/
theorem gate_prod {n : ℕ} (t : Fin n → B.Place) (d : Divisor B.Place) :
    (∏ j : B.Place, if mult B t j = 0 then 1 else
        (if d j then -(coordLog B.J j.val ^ mult B t j / (B.p j - 1)) else 0))
      = if ∀ j ∈ support B t, d j then
          ∏ j ∈ support B t, -(coordLog B.J j.val ^ mult B t j / (B.p j - 1)) else 0 := by
  have h1 : (∏ j : B.Place, if mult B t j = 0 then 1 else
        (if d j then -(coordLog B.J j.val ^ mult B t j / (B.p j - 1)) else 0))
      = ∏ j ∈ support B t, if mult B t j = 0 then 1 else
        (if d j then -(coordLog B.J j.val ^ mult B t j / (B.p j - 1)) else 0) :=
    (Finset.prod_subset (Finset.subset_univ (support B t)) (fun j _ hj => by
      rw [if_pos (by simpa [mem_support] using hj)])).symm
  have h2 : (∏ j ∈ support B t, if mult B t j = 0 then 1 else
        (if d j then -(coordLog B.J j.val ^ mult B t j / (B.p j - 1)) else 0))
      = ∏ j ∈ support B t,
        (if d j then -(coordLog B.J j.val ^ mult B t j / (B.p j - 1)) else 0) :=
    prod_congr rfl fun j hj => by rw [if_neg ((mem_support B t j).mp hj)]
  rw [h1, h2, prod_gate]

/-- Inserting the tuple's support leaves the complementary weight alone. -/
theorem drop_flipSet {n : ℕ} (t : Fin n → B.Place) {c : Divisor B.Place}
    (hc : ∀ j ∈ support B t, c j = false) :
    (fun j => flipSet B (support B t) c j && decide (mult B t j = 0)) = c := by
  funext j
  by_cases hj : j ∈ support B t
  · rw [flipSet_mem B hj, hc j hj, decide_eq_false ((mem_support B t j).mp hj)]
    simp [hc j hj]
  · rw [flipSet_not_mem B hj, decide_eq_true (by simpa [mem_support] using hj)]
    simp

theorem boxX_pos (I : Instance) (P : Finset ℕ) (a : ℝ) : 0 < (boxAt I P a).X :=
  Real.rpow_pos_of_pos (mul_pos (zero_lt_one.trans (weight_gt I))
    (zero_lt_one.trans_le (TraceError.conductor_ge I.D))) _

/-- The profile at an index with a whole set of primes inserted. -/
theorem profile_flipSet (I : Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ)
    (S : Finset (boxAt I P a).Place) {c : Divisor (boxAt I P a).Place}
    (hc : ∀ j ∈ S, c j = false) :
    profileOf (boxAt I P a) (extension a g) (flipSet (boxAt I P a) S c) =
      Squarefree.cut (boxAt I P a).p (boxAt I P a).X (flipSet (boxAt I P a) S c) *
        g ((∑ j ∈ S, coordLog I j.val) + log (index (boxAt I P a).p c) / T I) := by
  have h := log_index_flipSet (boxAt I P a) S hc
  rw [boxAt_J] at h
  rw [profileOf, argument I P g ha (ix_one _ _), h]

set_option maxHeartbeats 1600000 in
/-- The multi-prime analogue of `inner_shifted`: the divisor sum of
`moment_exact` is the prime factor of the tuple's support times the
common sum over indices avoiding that support, with the profile
evaluated at the argument shifted by `Σ_{p ∈ S} l_p`.  As at one place
the cutoff discrepancy is removed exactly, not estimated. -/
theorem inner_shiftedSet (I : Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg : Rank.Test a g) {n : ℕ} (t : Fin n → (boxAt I P a).Place) :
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
    have hcut := cut_flipSet_profile (boxAt I P a) hg (log_boxAt I P a) (boxX_pos I P a)
      (support (boxAt I P a) t) hc
    rw [boxAt_J] at hcut
    rw [if_pos hq, if_pos hq, drop_flipSet (boxAt I P a) t hc,
      profile_flipSet I P ha g _ hc, hcut]
    ring
  · rw [if_neg hq, if_neg hq]

/-- The mass of the indices meeting a set of primes, bounded by the sum
of the single-prime shares: a union bound, needed because the summands of
the correction have no sign. -/
theorem mass_meets_set (S : Finset B.Place) :
    (∑ c : Divisor B.Place, if ∀ j ∈ S, ¬ c j then 0 else
        Squarefree.weight B.p c * Squarefree.cut B.p B.X c)
      ≤ (∑ j ∈ S, 1/(B.p j - 1)) *
        ∑ c : Divisor B.Place, Squarefree.weight B.p c * Squarefree.cut B.p B.X c := by
  have hnn : ∀ (c : Divisor B.Place) (j : B.Place),
      (0:ℝ) ≤ if c j then Squarefree.weight B.p c * Squarefree.cut B.p B.X c else 0 := by
    intro c j
    cases hc : c j
    · simp [hc]
    · rw [if_pos (by simp [hc])]
      exact mul_nonneg (weight_nonneg B c) (cut_nonneg B c)
  have step : (∑ c : Divisor B.Place, if ∀ j ∈ S, ¬ c j then 0 else
      Squarefree.weight B.p c * Squarefree.cut B.p B.X c)
      ≤ ∑ j ∈ S, ∑ c : Divisor B.Place,
        (if c j then Squarefree.weight B.p c * Squarefree.cut B.p B.X c else 0) := by
    rw [Finset.sum_comm]
    refine sum_le_sum fun c _ => ?_
    by_cases h : ∀ j ∈ S, ¬ c j
    · rw [if_pos h]
      exact sum_nonneg fun j _ => hnn c j
    · rw [if_neg h]
      push_neg at h
      obtain ⟨j0, hj0, hcj0⟩ := h
      refine le_trans (le_of_eq (if_pos hcj0).symm)
        (Finset.single_le_sum (f := fun j =>
          (if c j then Squarefree.weight B.p c * Squarefree.cut B.p B.X c else 0))
          (fun j _ => hnn c j) hj0)
  refine step.trans ?_
  rw [Finset.sum_mul]
  exact sum_le_sum fun j _ => mass_with_prime B j

/-- The correction from the indices meeting a whole set of primes. -/
def corrSet (g : ℝ → ℝ) (u : ℝ) (S : Finset B.Place) : ℝ :=
  ∑ c : Divisor B.Place, if ∀ j ∈ S, ¬ c j then 0 else
    Squarefree.weight B.p c * Squarefree.cut B.p B.X c / (B.c * T B.J) *
      g (u + log (index B.p c) / T B.J)

/-- The restricted inner sum of `inner_shiftedSet` is the shifted common
evaluation minus the correction. -/
theorem inner_div_set (g : ℝ → ℝ) (u : ℝ) (S : Finset B.Place) :
    (∑ c : Divisor B.Place, if ∀ j ∈ S, ¬ c j then
        Squarefree.weight B.p c *
          (Squarefree.cut B.p B.X c * g (u + log (index B.p c) / T B.J)) else 0)
        / (B.c * T B.J) =
      (commonAtoms B).eval (fun x => g (u + x)) - corrSet B g u S := by
  rw [Finset.sum_div, commonAtoms_eval, corrSet, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  by_cases hc : ∀ j ∈ S, ¬ c j
  · rw [if_pos hc, if_pos hc, sub_zero]
    show _ = Squarefree.weight B.p c * Squarefree.cut B.p B.X c / (B.c * T B.J) * _
    ring
  · rw [if_neg hc, if_neg hc, zero_div]
    show 0 = Squarefree.weight B.p c * Squarefree.cut B.p B.X c / (B.c * T B.J) * _ - _
    ring

/-- The correction from a set of primes is at most the sum of their
`1/(p-1)` shares of the total mass. -/
theorem corr_set_le (hBc : 0 < B.c * T B.J) {g : ℝ → ℝ} {G : ℝ} (hG : ∀ x, |g x| ≤ G)
    (u : ℝ) (S : Finset B.Place) :
    |corrSet B g u S| ≤ G * (∑ j ∈ S, 1/(B.p j - 1)) * totalMass B := by
  have hG0 : 0 ≤ G := le_trans (abs_nonneg _) (hG 0)
  have hinv : (0:ℝ) ≤ (B.c * T B.J)⁻¹ := inv_nonneg.mpr hBc.le
  have key : |corrSet B g u S| ≤ G * ((∑ c : Divisor B.Place, if ∀ j ∈ S, ¬ c j then 0 else
      Squarefree.weight B.p c * Squarefree.cut B.p B.X c) * (B.c * T B.J)⁻¹) := by
    rw [corrSet, Finset.sum_mul, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
    by_cases hc : ∀ j ∈ S, ¬ c j
    · rw [if_pos hc, if_pos hc]
      simp
    · rw [if_neg hc, if_neg hc, abs_mul,
        abs_of_nonneg (div_nonneg (mul_nonneg (weight_nonneg B c) (cut_nonneg B c)) hBc.le),
        div_eq_mul_inv, mul_comm G]
      exact mul_le_mul_of_nonneg_left (hG _)
        (mul_nonneg (mul_nonneg (weight_nonneg B c) (cut_nonneg B c)) hinv)
  refine key.trans ?_
  rw [totalMass_inv]
  calc G * ((∑ c : Divisor B.Place, if ∀ j ∈ S, ¬ c j then 0 else
          Squarefree.weight B.p c * Squarefree.cut B.p B.X c) * (B.c * T B.J)⁻¹)
      ≤ G * (((∑ j ∈ S, 1/(B.p j - 1)) *
          ∑ c : Divisor B.Place, Squarefree.weight B.p c * Squarefree.cut B.p B.X c) *
          (B.c * T B.J)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mass_meets_set B S) hinv) hG0
    _ = G * (∑ j ∈ S, 1/(B.p j - 1)) *
          ((∑ c : Divisor B.Place, Squarefree.weight B.p c * Squarefree.cut B.p B.X c) *
            (B.c * T B.J)⁻¹) := by ring

/-- Every place of the box sits below the cutoff, so its coordinate is at
most `a`. -/
theorem coordLog_le (I : Instance) (P : Finset ℕ) (a : ℝ) (j : (boxAt I P a).Place) :
    coordLog I j.val ≤ a := by
  have hp := (boxAt I P a).prime_gt j
  have hu := T_positive I
  have he := Real.log_le_log (zero_lt_one.trans hp)
    (show (boxAt I P a).p j ≤ (boxAt I P a).X from
      (PrimeSum.prime_bounds (mem_sdiff.mp j.property).1).2)
  rw [log_boxAt I P a] at he
  rw [coordLog, div_le_iff₀ hu]
  exact he

theorem coordLog_nonneg (I : Instance) (P : Finset ℕ) (a : ℝ) (j : (boxAt I P a).Place) :
    0 ≤ coordLog I j.val :=
  div_nonneg (Real.log_nonneg ((boxAt I P a).prime_gt j).le) (T_positive I).le

include E hd hm hw hq in
/-- The analytic input for the correction at every multiplicity: one
extra factor `1/(p-1)` makes the prime sum of `l_p^n/(p-1)` vanish in the
limit, for every `n ≥ 1`.  The case `n = 1` is `share_tendsto`, and the
rest follows from `l_p ≤ a`. -/
theorem share_pow_tendsto (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun k => ∑ j : (boxAt (J k) P a).Place,
        coordLog (J k) j.val ^ n / ((boxAt (J k) P a).p j - 1) *
          (1/((boxAt (J k) P a).p j - 1)))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun k => a^(n-1) * ∑ j : (boxAt (J k) P a).Place,
      (primeAtoms (boxAt (J k) P a)).w j * (1/((boxAt (J k) P a).p j - 1)))
      atTop (𝓝 0) := by
    simpa using (share_tendsto J P E hd hm hw hq ha).const_mul (a^(n-1))
  refine squeeze_zero (fun k => ?_) (fun k => ?_) hlim
  · refine sum_nonneg fun j _ => ?_
    have hp1 : (0:ℝ) < (boxAt (J k) P a).p j - 1 := by
      linarith [(boxAt (J k) P a).prime_gt j]
    exact mul_nonneg (div_nonneg (pow_nonneg (coordLog_nonneg (J k) P a j) n) hp1.le)
      (by positivity)
  · rw [Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    have hp1 : (0:ℝ) < (boxAt (J k) P a).p j - 1 := by
      linarith [(boxAt (J k) P a).prime_gt j]
    have hne : ((boxAt (J k) P a).p j : ℝ) - 1 ≠ 0 := hp1.ne'
    have hl0 := coordLog_nonneg (J k) P a j
    have hpow : coordLog (J k) j.val ^ n ≤ a^(n-1) * coordLog (J k) j.val := by
      calc coordLog (J k) j.val ^ n
          = coordLog (J k) j.val ^ (n-1) * coordLog (J k) j.val := by
            rw [← pow_succ]
            congr 1
            omega
        _ ≤ a^(n-1) * coordLog (J k) j.val :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hl0 (coordLog_le (J k) P a j) _) hl0
    have hq2 : (0:ℝ) ≤ 1/((((boxAt (J k) P a).p j : ℝ) - 1) *
        (((boxAt (J k) P a).p j : ℝ) - 1)) := by positivity
    rw [prime_w_eq]
    calc coordLog (J k) j.val ^ n / ((boxAt (J k) P a).p j - 1) *
          (1/((boxAt (J k) P a).p j - 1))
        = coordLog (J k) j.val ^ n *
            (1/((((boxAt (J k) P a).p j : ℝ) - 1) *
              (((boxAt (J k) P a).p j : ℝ) - 1))) := by field_simp
      _ ≤ (a^(n-1) * coordLog (J k) j.val) *
            (1/((((boxAt (J k) P a).p j : ℝ) - 1) *
              (((boxAt (J k) P a).p j : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_right hpow hq2
      _ = a^(n-1) * (coordLog (J k) j.val / ((boxAt (J k) P a).p j - 1) *
            (1/((boxAt (J k) P a).p j - 1))) := by
          field_simp

/-- The multiplicities of a tuple partition its index set. -/
theorem mult_sum {n : ℕ} (t : Fin n → B.Place) : ∑ j : B.Place, mult B t j = n := by
  have h := Finset.card_eq_sum_card_fiberwise
    (fun (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) => mem_univ (t i))
  simpa [mult] using h.symm

/-- A product over the support with multiplicities is a product over the
tuple. -/
theorem prod_mult_pow {n : ℕ} (t : Fin n → B.Place) (f : B.Place → ℝ) :
    (∏ j ∈ support B t, f j ^ mult B t j) = ∏ i, f (t i) := by
  have h : (∏ i, f (t i)) = ∏ j : B.Place, f j ^ mult B t j := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := t) (fun i _ => mem_univ (t i))]
    refine prod_congr rfl fun j _ => ?_
    have hj : ∀ i ∈ univ.filter (fun i => t i = j), f (t i) = f j :=
      fun i hi => by rw [(mem_filter.mp hi).2]
    rw [prod_congr rfl hj, Finset.prod_const]
    rfl
  rw [h]
  exact Finset.prod_subset (Finset.subset_univ _) (fun j _ hj => by
    rw [show mult B t j = 0 from by simpa [mem_support] using hj, pow_zero])

/-- The prime factor of a tuple: a sign, the product of the coordinates
along the tuple, and one `1/(p-1)` for each distinct place.  The repeated
places are not suppressed, which is why the orders above one cancel
rather than vanish termwise. -/
theorem primeFactor_eq {n : ℕ} (t : Fin n → B.Place) :
    (∏ j ∈ support B t, -(coordLog B.J j.val ^ mult B t j / (B.p j - 1)))
      = (-1:ℝ)^(support B t).card * ((∏ i, coordLog B.J (t i).val) *
        ∏ j ∈ support B t, 1/(B.p j - 1)) := by
  have h1 : ∀ j : B.Place, -(coordLog B.J j.val ^ mult B t j / (B.p j - 1))
      = (-1 : ℝ) * (coordLog B.J j.val ^ mult B t j * (1/(B.p j - 1))) := by
    intro j
    ring
  rw [prod_congr rfl (fun j _ => h1 j), Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, prod_mult_pow]

set_option maxHeartbeats 1600000 in
/-- The `n`-th coefficient of (21.4) in limit-ready form: a sum over
tuples of the prime factor of the tuple's support against the common
evaluation at the shifted argument, minus the correction from the indices
that meet the support.  Exact, for every `n`. -/
theorem moment_shifted (I : Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg : Rank.Test a g) (n : ℕ) :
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
  rw [inner_shiftedSet I P ha hg t, mul_div_assoc, hdiv]

theorem support_card_le {n : ℕ} (t : Fin n → B.Place) : (support B t).card ≤ n := by
  calc (support B t).card = ∑ _j ∈ support B t, 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ j ∈ support B t, mult B t j :=
        sum_le_sum fun j hj => Nat.one_le_iff_ne_zero.mpr ((mem_support B t j).mp hj)
    _ ≤ ∑ j : B.Place, mult B t j :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = n := mult_sum B t

/-- The combinatorial weight of a support: the sum of the products of the
coordinates along the tuples whose support is exactly `S`, that is over
the surjections of `Fin n` onto `S`. -/
def surjSum (S : Finset B.Place) (n : ℕ) : ℝ :=
  ∑ t ∈ (univ : Finset (Fin n → B.Place)).filter (fun t => support B t = S),
    ∏ i, coordLog B.J (t i).val

set_option maxHeartbeats 1600000 in
/-- The `n`-th coefficient of (21.4), grouped by the support of the
tuple.  Each support contributes a sign, one `1/(p-1)` for each of its
primes, its combinatorial weight, and the common evaluation at the
argument shifted by `Σ_{p ∈ S} l_p`, less the correction. -/
theorem moment_grouped (I : Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg : Rank.Test a g) (n : ℕ) :
    singleMoment (boxAt I P a) (extension a g) n =
      ∑ S ∈ (univ : Finset (boxAt I P a).Place).powerset,
        (-1:ℝ)^S.card * (∏ j ∈ S, 1/((boxAt I P a).p j - 1)) *
          surjSum (boxAt I P a) S n *
          ((commonAtoms (boxAt I P a)).eval
              (fun x => g ((∑ j ∈ S, coordLog I j.val) + x))
            - corrSet (boxAt I P a) g (∑ j ∈ S, coordLog I j.val) S) := by
  rw [moment_shifted I P ha hg n,
    ← Finset.sum_fiberwise_of_maps_to (g := fun t : Fin n → (boxAt I P a).Place =>
      support (boxAt I P a) t) (fun t _ => Finset.mem_powerset.mpr (Finset.subset_univ _))]
  refine sum_congr rfl fun S _ => ?_
  have hterm : ∀ t ∈ (univ : Finset (Fin n → (boxAt I P a).Place)).filter
      (fun t => support (boxAt I P a) t = S),
      (∏ j ∈ support (boxAt I P a) t,
          -(coordLog I j.val ^ mult (boxAt I P a) t j / ((boxAt I P a).p j - 1))) *
        ((commonAtoms (boxAt I P a)).eval
            (fun x => g ((∑ j ∈ support (boxAt I P a) t, coordLog I j.val) + x))
          - corrSet (boxAt I P a) g
              (∑ j ∈ support (boxAt I P a) t, coordLog I j.val)
              (support (boxAt I P a) t))
      = ((-1:ℝ)^S.card * (∏ j ∈ S, 1/((boxAt I P a).p j - 1))) *
          (∏ i, coordLog I (t i).val) *
          ((commonAtoms (boxAt I P a)).eval
              (fun x => g ((∑ j ∈ S, coordLog I j.val) + x))
            - corrSet (boxAt I P a) g (∑ j ∈ S, coordLog I j.val) S) := by
    intro t ht
    have hS : support (boxAt I P a) t = S := (mem_filter.mp ht).2
    have hpf := primeFactor_eq (boxAt I P a) t
    rw [boxAt_J] at hpf
    rw [hS] at hpf
    rw [hS, hpf]
    ring
  rw [sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  rfl

theorem mem_support_self {n : ℕ} (t : Fin n → B.Place) (i : Fin n) : t i ∈ support B t := by
  rw [mem_support, mult]
  exact Finset.card_ne_zero_of_mem (mem_filter.mpr ⟨mem_univ i, rfl⟩)

theorem support_subset_of_mem {n : ℕ} {t : Fin n → B.Place} {S : Finset B.Place}
    (h : ∀ i, t i ∈ S) : support B t ⊆ S := by
  intro j hj
  rw [mem_support, mult] at hj
  obtain ⟨i, hi⟩ := Finset.card_ne_zero.mp hj
  rw [← (mem_filter.mp hi).2]
  exact h i

/-- Every tuple into `S` has its support somewhere in the powerset of
`S`, so the `n`-th power of the coordinate sum of `S` splits into the
combinatorial weights of its subsets.  This is the input to the
inclusion-exclusion for `surjSum`. -/
theorem subset_pow (S : Finset B.Place) (n : ℕ) :
    (∑ j ∈ S, coordLog B.J j.val)^n = ∑ R ∈ S.powerset, surjSum B R n := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => S)
    (fun (_ : Fin n) (j : B.Place) => coordLog B.J j.val)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [h, ← Finset.sum_fiberwise_of_maps_to (g := fun t : Fin n → B.Place => support B t)
    (fun t ht => Finset.mem_powerset.mpr
      (support_subset_of_mem B (fun i => Fintype.mem_piFinset.mp ht i)))]
  refine sum_congr rfl fun R hR => ?_
  rw [surjSum]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext t
  simp only [mem_filter, Fintype.mem_piFinset, mem_univ, true_and]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  have hi := mem_support_self B t i
  rw [h] at hi
  exact Finset.mem_powerset.mp hR hi

/-- `Atoms.Regular.uniform` with the parameter in an arbitrary compact
set instead of `Icc 0 a`.  The iterated prime limits need the parameter
to range over the accumulated shift, which leaves `[0,a]`. -/
theorem regular_uniform_on {A : ℕ → Atoms} {b : ℝ} (h : Atoms.Regular A b) (hb : 0 < b)
    {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsCompact S)
    {f g : X → ℝ → ℝ} (hf : ∀ x t, HasDerivAt (f x) (g x t) t)
    (hc : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ S,
      |(A k).eval (f x) - ∫ t in (0:ℝ)..b, f x t| ≤ ε := by
  have hi := hS.prod (isCompact_Icc (a := (0:ℝ)) (b := b))
  obtain ⟨C, hC⟩ := hi.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨D, hD⟩ := hi.exists_bound_of_continuousOn hc.continuousOn
  set W := |C| + |D| + 1 with hW
  have hpos : 0 < W := by rw [hW]; positivity
  intro ε hε
  have he : 0 < ε/(W*(1+b)) := by positivity
  filter_upwards [h.discrepancy he] with k hk x hx
  have hcg : Continuous (g x) := hg.comp (continuous_const.prodMk continuous_id)
  have hd : |f x b| ≤ W := by
    have hh := hD (x, b) ⟨hx, hb.le, le_rfl⟩
    rw [Real.norm_eq_abs] at hh
    exact hh.trans (by rw [hW]; linarith [le_abs_self D, abs_nonneg C])
  have hu (t : ℝ) (ht : t ∈ Set.Icc 0 b) : |g x t| ≤ W := by
    have hh := hC (x, t) ⟨hx, ht⟩
    rw [Real.norm_eq_abs] at hh
    exact hh.trans (by rw [hW]; linarith [le_abs_self C, abs_nonneg D])
  apply (Atoms.bound hb (h.1 k) (hf x) hcg hpos.le hd hu hk).trans_eq
  rw [mul_comm W, mul_assoc, div_mul_cancel₀ _ (by positivity)]

include E hd hm hw hq in
/-- `prime_power_limit` uniformly in a parameter: the prime measures of
weight `l_p^(m+1)/(p-1)` test a smooth family against `∫₀ᵃ t^m f x t`
with an error uniform over any compact parameter set. -/
theorem prime_power_uniform (ha : 0 < a) {X : Type} [TopologicalSpace X] {S : Set X}
    (hS : IsCompact S) {f g : X → ℝ → ℝ} (hf : ∀ x t, HasDerivAt (f x) (g x t) t)
    (hc : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) (m : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ S,
      |(∑ j : (boxAt (J k) P a).Place,
          coordLog (J k) j.val ^ (m+1) / ((boxAt (J k) P a).p j - 1) *
            f x (coordLog (J k) j.val))
        - ∫ t in (0:ℝ)..a, t^m * f x t| ≤ ε := by
  have key := regular_uniform_on (prime_regular J P a E hd hm hw hq) ha hS
    (f := fun x t => t^m * f x t)
    (g := fun x t => (m:ℝ) * t^(m-1) * f x t + t^m * g x t)
    (fun x t => (hasDerivAt_pow m t).mul (hf x t))
    ((continuous_snd.pow m).mul hc)
    (((continuous_const.mul (continuous_snd.pow (m-1))).mul hc).add
      ((continuous_snd.pow m).mul hg))
  intro ε hε
  filter_upwards [key ε hε] with k hk x hx
  have heq : (∑ j : (boxAt (J k) P a).Place,
      coordLog (J k) j.val ^ (m+1) / ((boxAt (J k) P a).p j - 1) *
        f x (coordLog (J k) j.val))
      = (primeAtoms (boxAt (J k) P a)).eval (fun t => t^m * f x t) := by
    rw [Atoms.eval]
    refine sum_congr rfl fun j _ => ?_
    show _ = coordLog (J k) j.val / ((boxAt (J k) P a).p j - 1) *
      (coordLog (J k) j.val ^ m * f x (coordLog (J k) j.val))
    rw [pow_succ]
    ring
  rw [heq]
  exact hk x hx

/-- An antiderivative of a continuous function. -/
def antideriv (F : ℝ → ℝ) (y : ℝ) : ℝ := ∫ u in (0:ℝ)..y, F u

theorem antideriv_hasDeriv {F : ℝ → ℝ} (hF : Continuous F) (y : ℝ) :
    HasDerivAt (antideriv F) (F y) y :=
  intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable _ _)
    (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt

theorem antideriv_smooth {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (antideriv F) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun y => (antideriv_hasDeriv hF.continuous y).differentiableAt, ?_⟩
  have h : deriv (antideriv F) = F :=
    funext fun y => (antideriv_hasDeriv hF.continuous y).deriv
  rw [h]
  exact hF

/-- The shift integral of (21.4): the operator the iterated prime limits
produce at each level. -/
def shiftPow (a : ℝ) (m : ℕ) (F : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..a, t^m * F (x + t)

theorem shiftPow_zero {F : ℝ → ℝ} (hF : Continuous F) (a x : ℝ) :
    shiftPow a 0 F x = antideriv F (x + a) - antideriv F x := by
  rw [shiftPow]
  simp only [pow_zero, one_mul]
  rw [intervalIntegral.integral_comp_add_left F x, add_zero, antideriv, antideriv,
    intervalIntegral.integral_interval_sub_left (hF.intervalIntegrable _ _)
      (hF.intervalIntegrable _ _)]

/-- One integration by parts lowers the weight and raises the function to
an antiderivative.  This is the recursion that makes the shift integral
smooth without differentiating under the integral sign. -/
theorem shiftPow_succ {F : ℝ → ℝ} (hF : Continuous F) (a x : ℝ) (m : ℕ) :
    shiftPow a (m+1) F x
      = a^(m+1) * antideriv F (x + a) - ((m:ℝ)+1) * shiftPow a m (antideriv F) x := by
  have hu : ∀ t ∈ Set.uIcc (0:ℝ) a,
      HasDerivAt (fun t : ℝ => t^(m+1)) (((m:ℝ)+1) * t^m) t := by
    intro t _
    simpa using hasDerivAt_pow (m+1) t
  have hv : ∀ t ∈ Set.uIcc (0:ℝ) a,
      HasDerivAt (fun t : ℝ => antideriv F (x + t)) (F (x + t)) t := by
    intro t _
    simpa using (antideriv_hasDeriv hF (x + t)).comp t ((hasDerivAt_id t).const_add x)
  have hu' : IntervalIntegrable (fun t : ℝ => ((m:ℝ)+1) * t^m) MeasureTheory.volume 0 a :=
    (continuous_const.mul (continuous_pow m)).intervalIntegrable _ _
  have hv' : IntervalIntegrable (fun t : ℝ => F (x + t)) MeasureTheory.volume 0 a :=
    (hF.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hip := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  rw [shiftPow, hip, shiftPow, zero_pow (Nat.succ_ne_zero m), zero_mul, sub_zero,
    ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

theorem shiftPow_smooth (a : ℝ) : ∀ (m : ℕ) (F : ℝ → ℝ), ContDiff ℝ ∞ F →
    ContDiff ℝ ∞ (shiftPow a m F) := by
  intro m
  induction m with
  | zero =>
      intro F hF
      have h : shiftPow a 0 F = fun x => antideriv F (x + a) - antideriv F x :=
        funext fun x => shiftPow_zero hF.continuous a x
      rw [h]
      exact ((antideriv_smooth hF).comp (contDiff_id.add contDiff_const)).sub
        (antideriv_smooth hF)
  | succ m ih =>
      intro F hF
      have h : shiftPow a (m+1) F = fun x => a^(m+1) * antideriv F (x + a) -
          ((m:ℝ)+1) * shiftPow a m (antideriv F) x :=
        funext fun x => shiftPow_succ hF.continuous a x m
      rw [h]
      exact (contDiff_const.mul
          ((antideriv_smooth hF).comp (contDiff_id.add contDiff_const))).sub
        (contDiff_const.mul (ih (antideriv F) (antideriv_smooth hF)))

/-- The nested prime sums produced by a tuple of multiplicities. -/
def nestedPrime (C : Box) : List ℕ → (ℝ → ℝ) → ℝ → ℝ
  | [], F, x => F x
  | c :: cs, F, x => ∑ j : C.Place, coordLog C.J j.val ^ (c+1) / (C.p j - 1) *
      nestedPrime C cs F (x + coordLog C.J j.val)

/-- Their limit: the iterated shift integrals. -/
def nestedInt (a : ℝ) : List ℕ → (ℝ → ℝ) → ℝ → ℝ
  | [], F, x => F x
  | c :: cs, F, x => shiftPow a c (nestedInt a cs F) x

theorem nestedInt_smooth (a : ℝ) : ∀ (cs : List ℕ) (F : ℝ → ℝ), ContDiff ℝ ∞ F →
    ContDiff ℝ ∞ (nestedInt a cs F) := by
  intro cs
  induction cs with
  | nil => intro F hF; exact hF
  | cons c cs ih => intro F hF; exact shiftPow_smooth a c _ (ih F hF)

include E hd hm hw hq in
/-- The total weight of the prime measure at multiplicity `c+1` is
eventually bounded, since every coordinate is at most `a`. -/
theorem prime_weight_bound (ha : 0 < a) (c : ℕ) :
    ∀ᶠ k in atTop, (∑ j : (boxAt (J k) P a).Place,
      coordLog (J k) j.val ^ (c+1) / ((boxAt (J k) P a).p j - 1)) ≤ a^c * (a+1) := by
  filter_upwards [(prime_regular J P a E hd hm hw hq).mass ha] with k hk
  have step : ∀ j : (boxAt (J k) P a).Place,
      coordLog (J k) j.val ^ (c+1) / ((boxAt (J k) P a).p j - 1)
        ≤ a^c * (primeAtoms (boxAt (J k) P a)).w j := by
    intro j
    have hp1 : (0:ℝ) < (boxAt (J k) P a).p j - 1 := by
      linarith [(boxAt (J k) P a).prime_gt j]
    have hl0 := coordLog_nonneg (J k) P a j
    have h1 : coordLog (J k) j.val ^ (c+1) ≤ a^c * coordLog (J k) j.val := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hl0 (coordLog_le (J k) P a j) c) hl0
    rw [prime_w_eq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 hp1.le
  calc (∑ j : (boxAt (J k) P a).Place,
        coordLog (J k) j.val ^ (c+1) / ((boxAt (J k) P a).p j - 1))
      ≤ ∑ j : (boxAt (J k) P a).Place, a^c * (primeAtoms (boxAt (J k) P a)).w j :=
        sum_le_sum fun j _ => step j
    _ = a^c * ∑ j : (boxAt (J k) P a).Place, (primeAtoms (boxAt (J k) P a)).w j := by
        rw [Finset.mul_sum]
    _ ≤ a^c * (a+1) := mul_le_mul_of_nonneg_left hk (pow_nonneg ha.le c)

include E hd hm hw hq in
/-- The nested prime sums converge to the iterated shift integrals,
uniformly on every bounded range of the accumulated shift.  The induction
is on the tuple of multiplicities: the inner sum is replaced by its limit
at a cost of the total prime weight, and `prime_power_uniform` turns the
outer sum into one more shift integral. -/
theorem nested_prime_limit (ha : 0 < a) :
    ∀ (cs : List ℕ) (F : ℝ → ℝ), ContDiff ℝ ∞ F → ∀ b : ℝ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, ∀ x ∈ Set.Icc (0:ℝ) b,
        |nestedPrime (boxAt (J k) P a) cs F x - nestedInt a cs F x| ≤ ε := by
  intro cs
  induction cs with
  | nil =>
      intro F _ b ε hε
      filter_upwards with k x _
      show |F x - F x| ≤ ε
      rw [sub_self, abs_zero]
      exact hε.le
  | cons c cs ih =>
      intro F hF b ε hε
      have hH : ContDiff ℝ ∞ (nestedInt a cs F) := nestedInt_smooth a cs F hF
      obtain ⟨hdiff, hderiv⟩ := contDiff_infty_iff_deriv.mp hH
      have hM : (0:ℝ) < a^c * (a+1) + 1 := by positivity
      have h1 : (0:ℝ) < ε/(2*(a^c*(a+1)+1)) := by positivity
      have hcf : Continuous (Function.uncurry
          fun x t : ℝ => nestedInt a cs F (x + t)) :=
        hH.continuous.comp (continuous_fst.add continuous_snd)
      have hcg : Continuous (Function.uncurry
          fun x t : ℝ => deriv (nestedInt a cs F) (x + t)) :=
        hderiv.continuous.comp (continuous_fst.add continuous_snd)
      have hdf : ∀ x t : ℝ, HasDerivAt (fun t => nestedInt a cs F (x + t))
          (deriv (nestedInt a cs F) (x + t)) t := by
        intro x t
        simpa using (hdiff (x + t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add x)
      filter_upwards [ih F hF (b + a) _ h1,
        prime_power_uniform J P E hd hm hw hq ha (isCompact_Icc (a := (0:ℝ)) (b := b))
          hdf hcf hcg c _ (half_pos hε),
        prime_weight_bound J P E hd hm hw hq ha c] with k hin hout hmass x hx
      have hshift : ∀ j : (boxAt (J k) P a).Place,
          x + coordLog (J k) j.val ∈ Set.Icc (0:ℝ) (b + a) := by
        intro j
        exact ⟨by linarith [hx.1, coordLog_nonneg (J k) P a j],
          by linarith [hx.2, coordLog_le (J k) P a j]⟩
      have hwnn : ∀ j : (boxAt (J k) P a).Place, (0:ℝ) ≤
          coordLog (J k) j.val ^ (c+1) / ((boxAt (J k) P a).p j - 1) := by
        intro j
        have hp1 : (0:ℝ) < (boxAt (J k) P a).p j - 1 := by
          linarith [(boxAt (J k) P a).prime_gt j]
        exact div_nonneg (pow_nonneg (coordLog_nonneg (J k) P a j) _) hp1.le
      have hsplit : |nestedPrime (boxAt (J k) P a) (c :: cs) F x
            - nestedInt a (c :: cs) F x|
          ≤ |∑ j : (boxAt (J k) P a).Place,
                coordLog (J k) j.val ^ (c+1) / ((boxAt (J k) P a).p j - 1) *
                  (nestedPrime (boxAt (J k) P a) cs F (x + coordLog (J k) j.val)
                    - nestedInt a cs F (x + coordLog (J k) j.val))|
            + |(∑ j : (boxAt (J k) P a).Place,
                  coordLog (J k) j.val ^ (c+1) / ((boxAt (J k) P a).p j - 1) *
                    nestedInt a cs F (x + coordLog (J k) j.val))
                - ∫ t in (0:ℝ)..a, t^c * nestedInt a cs F (x + t)| := by
        have hu : (∑ j : (boxAt (J k) P a).Place,
              coordLog (J k) j.val ^ (c+1) / ((boxAt (J k) P a).p j - 1) *
                (nestedPrime (boxAt (J k) P a) cs F (x + coordLog (J k) j.val)
                  - nestedInt a cs F (x + coordLog (J k) j.val)))
            = (∑ j : (boxAt (J k) P a).Place,
                coordLog (J k) j.val ^ (c+1) / ((boxAt (J k) P a).p j - 1) *
                  nestedPrime (boxAt (J k) P a) cs F (x + coordLog (J k) j.val))
              - ∑ j : (boxAt (J k) P a).Place,
                coordLog (J k) j.val ^ (c+1) / ((boxAt (J k) P a).p j - 1) *
                  nestedInt a cs F (x + coordLog (J k) j.val) := by
          rw [← Finset.sum_sub_distrib]
          exact sum_congr rfl fun j _ => by ring
        refine le_trans (le_of_eq ?_) (abs_add _ _)
        rw [hu]
        show |(∑ j : (boxAt (J k) P a).Place,
            coordLog (J k) j.val ^ (c+1) / ((boxAt (J k) P a).p j - 1) *
              nestedPrime (boxAt (J k) P a) cs F (x + coordLog (J k) j.val))
            - shiftPow a c (nestedInt a cs F) x| = _
        rw [shiftPow]
        congr 1
        ring
      refine hsplit.trans ?_
      have hA : |∑ j : (boxAt (J k) P a).Place,
            coordLog (J k) j.val ^ (c+1) / ((boxAt (J k) P a).p j - 1) *
              (nestedPrime (boxAt (J k) P a) cs F (x + coordLog (J k) j.val)
                - nestedInt a cs F (x + coordLog (J k) j.val))|
          ≤ (a^c * (a+1)) * (ε/(2*(a^c*(a+1)+1))) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hstep : ∀ j ∈ (univ : Finset (boxAt (J k) P a).Place),
            |coordLog (J k) j.val ^ (c+1) / ((boxAt (J k) P a).p j - 1) *
              (nestedPrime (boxAt (J k) P a) cs F (x + coordLog (J k) j.val)
                - nestedInt a cs F (x + coordLog (J k) j.val))|
            ≤ coordLog (J k) j.val ^ (c+1) / ((boxAt (J k) P a).p j - 1) *
              (ε/(2*(a^c*(a+1)+1))) := by
          intro j _
          rw [abs_mul, abs_of_nonneg (hwnn j)]
          exact mul_le_mul_of_nonneg_left (hin _ (hshift j)) (hwnn j)
        refine (sum_le_sum hstep).trans ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hmass h1.le
      refine le_trans (add_le_add hA (hout x hx)) ?_
      have hM0 : (0:ℝ) ≤ a^c * (a+1) := by positivity
      have hle : (a^c * (a+1)) * (ε/(2*(a^c*(a+1)+1))) ≤ ε/2 := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)]
        nlinarith [hε.le, hM0]
      linarith

theorem coordLog_place_nonneg (C : Box) (j : C.Place) : 0 ≤ coordLog C.J j.val :=
  div_nonneg (Real.log_nonneg (C.prime_gt j).le) (T_positive C.J).le

theorem place_sub_pos (C : Box) (j : C.Place) : (0:ℝ) < C.p j - 1 := by
  linarith [C.prime_gt j]

/-- A uniform bound on the nested prime sums: each level contributes its
total weight.  This is what makes the tuples with a repeated place
negligible. -/
theorem nestedPrime_abs_le (C : Box) {F : ℝ → ℝ} {M w : ℝ} (hF : ∀ y, |F y| ≤ M)
    (hw : 0 ≤ w) :
    ∀ (cs : List ℕ), (∀ c ∈ cs, (∑ j : C.Place,
        coordLog C.J j.val ^ (c+1) / (C.p j - 1)) ≤ w) →
      ∀ x : ℝ, |nestedPrime C cs F x| ≤ w ^ cs.length * M := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hF 0)
  intro cs
  induction cs with
  | nil =>
      intro _ x
      simpa using hF x
  | cons c cs ih =>
      intro hlev x
      have hwnn : ∀ j : C.Place, (0:ℝ) ≤ coordLog C.J j.val ^ (c+1) / (C.p j - 1) :=
        fun j => div_nonneg (pow_nonneg (coordLog_place_nonneg C j) _) (place_sub_pos C j).le
      have hrec : ∀ j : C.Place, |nestedPrime C cs F (x + coordLog C.J j.val)|
          ≤ w ^ cs.length * M :=
        fun j => ih (fun c' hc' => hlev c' (List.mem_cons_of_mem _ hc')) _
      show |∑ j : C.Place, coordLog C.J j.val ^ (c+1) / (C.p j - 1) *
          nestedPrime C cs F (x + coordLog C.J j.val)| ≤ _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hstep : ∀ j ∈ (univ : Finset C.Place),
          |coordLog C.J j.val ^ (c+1) / (C.p j - 1) *
            nestedPrime C cs F (x + coordLog C.J j.val)|
          ≤ coordLog C.J j.val ^ (c+1) / (C.p j - 1) * (w ^ cs.length * M) := by
        intro j _
        rw [abs_mul, abs_of_nonneg (hwnn j)]
        exact mul_le_mul_of_nonneg_left (hrec j) (hwnn j)
      refine (sum_le_sum hstep).trans ?_
      rw [← Finset.sum_mul, List.length_cons, pow_succ]
      calc (∑ j : C.Place, coordLog C.J j.val ^ (c+1) / (C.p j - 1)) * (w ^ cs.length * M)
          ≤ w * (w ^ cs.length * M) :=
            mul_le_mul_of_nonneg_right (hlev c List.mem_cons_self)
              (mul_nonneg (pow_nonneg hw _) hM)
        _ = w ^ cs.length * w * M := by ring

/-- The same bound with one extra factor `1/(p-1)` at the outer level.
Together with `share_pow_tendsto` this is what sends a repeated place to
zero. -/
theorem nestedPrime_defect_le (C : Box) {F : ℝ → ℝ} {M w : ℝ} (hF : ∀ y, |F y| ≤ M)
    (hw : 0 ≤ w) (cs : List ℕ)
    (hlev : ∀ c ∈ cs, (∑ j : C.Place, coordLog C.J j.val ^ (c+1) / (C.p j - 1)) ≤ w)
    (c : ℕ) (x : ℝ) :
    |∑ j : C.Place, coordLog C.J j.val ^ (c+1) / (C.p j - 1) * (1/(C.p j - 1)) *
        nestedPrime C cs F (x + coordLog C.J j.val)|
      ≤ (∑ j : C.Place, coordLog C.J j.val ^ (c+1) / (C.p j - 1) * (1/(C.p j - 1))) *
        (w ^ cs.length * M) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hF 0)
  have hwnn : ∀ j : C.Place, (0:ℝ) ≤
      coordLog C.J j.val ^ (c+1) / (C.p j - 1) * (1/(C.p j - 1)) := by
    intro j
    exact mul_nonneg
      (div_nonneg (pow_nonneg (coordLog_place_nonneg C j) _) (place_sub_pos C j).le)
      (one_div_nonneg.mpr (place_sub_pos C j).le)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hstep : ∀ j ∈ (univ : Finset C.Place),
      |coordLog C.J j.val ^ (c+1) / (C.p j - 1) * (1/(C.p j - 1)) *
        nestedPrime C cs F (x + coordLog C.J j.val)|
      ≤ coordLog C.J j.val ^ (c+1) / (C.p j - 1) * (1/(C.p j - 1)) *
        (w ^ cs.length * M) := by
    intro j _
    rw [abs_mul, abs_of_nonneg (hwnn j)]
    exact mul_le_mul_of_nonneg_left (nestedPrime_abs_le C hF hw cs hlev _) (hwnn j)
  refine (sum_le_sum hstep).trans ?_
  rw [← Finset.sum_mul]

include E hd hm hw hq in
/-- The pointwise form of `nested_prime_limit`, as the assembly needs
it. -/
theorem nested_prime_tendsto (ha : 0 < a) (cs : List ℕ) (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
    Tendsto (fun k => nestedPrime (boxAt (J k) P a) cs F 0) atTop
      (𝓝 (nestedInt a cs F 0)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [nested_prime_limit J P E hd hm hw hq ha cs F hF 0 (ε/2)
    (half_pos hε)] with k hk
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hk 0 ⟨le_rfl, le_rfl⟩) (half_lt_self hε)

/-- Two functions on the subsets of a finite type that have equal sums
over every powerset are equal.  This is the uniqueness that makes the
multinomial expansion of `surjSum` available without inverting anything
over the subset lattice. -/
theorem subset_sum_unique {α : Type} [Fintype α] (A C : Finset α → ℝ)
    (h : ∀ S : Finset α, ∑ R ∈ S.powerset, A R = ∑ R ∈ S.powerset, C R) :
    ∀ S : Finset α, A S = C S := by
  intro S
  induction S using Finset.strongInduction with
  | _ S ih =>
    have hA := h S
    rw [← Finset.add_sum_erase _ A (Finset.mem_powerset_self S),
      ← Finset.add_sum_erase _ C (Finset.mem_powerset_self S)] at hA
    have heq : ∑ R ∈ S.powerset.erase S, A R = ∑ R ∈ S.powerset.erase S, C R := by
      refine sum_congr rfl fun R hR => ?_
      exact ih R (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.mem_powerset.mp (Finset.mem_of_mem_erase hR), Finset.ne_of_mem_erase hR⟩)
    linarith

/-- A multinomial coefficient does not see the places where its exponent
vanishes. -/
theorem multinomial_restrict {α : Type} {R S : Finset α} (hRS : R ⊆ S)
    (k : α → ℕ) (hk : ∀ j ∈ S, k j ≠ 0 → j ∈ R) :
    Nat.multinomial S k = Nat.multinomial R k := by
  have hfac : ∏ i ∈ R, Nat.factorial (k i) = ∏ i ∈ S, Nat.factorial (k i) := by
    refine Finset.prod_subset hRS fun x hx hnx => ?_
    have hz : k x = 0 := by
      by_contra hc
      exact hnx (hk x hx hc)
    rw [hz, Nat.factorial_zero]
  have hsum : ∑ i ∈ R, k i = ∑ i ∈ S, k i := by
    refine Finset.sum_subset hRS fun x hx hnx => ?_
    by_contra hc
    exact hnx (hk x hx hc)
  have h1 := Nat.multinomial_spec S k
  have h2 := Nat.multinomial_spec R k
  rw [← hfac, ← hsum, ← h2] at h1
  exact Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun i _ => Nat.factorial_pos _) h1

/-- Nor does the monomial. -/
theorem prod_restrict {R S : Finset B.Place} (hRS : R ⊆ S) (k : B.Place → ℕ)
    (hk : ∀ j ∈ S, k j ≠ 0 → j ∈ R) :
    ∏ j ∈ S, coordLog B.J j.val ^ k j = ∏ j ∈ R, coordLog B.J j.val ^ k j := by
  refine (Finset.prod_subset hRS fun x hx hnx => ?_).symm
  have hz : k x = 0 := by
    by_contra hc
    exact hnx (hk x hx hc)
  rw [hz, pow_zero]

/-- The compositions of `n` into parts indexed by `S`, all of them
positive, weighted by their multinomial coefficients.  This is what one
group of `moment_grouped` contributes. -/
def multiTerm (S : Finset B.Place) (n : ℕ) : ℝ :=
  ∑ k ∈ (Finset.piAntidiag S n).filter (fun k => ∀ j ∈ S, k j ≠ 0),
    (Nat.multinomial S k : ℝ) * ∏ j ∈ S, coordLog B.J j.val ^ k j

/-- Summing `multiTerm` over the subsets of `S` gives back the power, by
the multinomial theorem: a composition supported anywhere in `S` is a
composition with positive parts on exactly one subset of `S`. -/
theorem multiTerm_sum (S : Finset B.Place) (n : ℕ) :
    ∑ R ∈ S.powerset, multiTerm B R n = (∑ j ∈ S, coordLog B.J j.val) ^ n := by
  rw [Finset.sum_pow_eq_sum_piAntidiag S (fun j => coordLog B.J j.val) n,
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.piAntidiag S n) (t := S.powerset)
      (g := fun k => S.filter (fun j => k j ≠ 0))
      (fun k _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _))]
  refine sum_congr rfl fun R hR => ?_
  have hRS : R ⊆ S := Finset.mem_powerset.mp hR
  have hset : (Finset.piAntidiag S n).filter (fun k => S.filter (fun j => k j ≠ 0) = R)
      = (Finset.piAntidiag R n).filter (fun k => ∀ j ∈ R, k j ≠ 0) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_piAntidiag]
    constructor
    · rintro ⟨⟨hsum, hsupp⟩, hfil⟩
      have hk : ∀ j, k j ≠ 0 → j ∈ R := by
        intro j hj
        rw [← hfil]
        exact Finset.mem_filter.mpr ⟨hsupp j hj, hj⟩
      refine ⟨⟨(Finset.sum_subset hRS fun x _ hnx => ?_).trans hsum, hk⟩, ?_⟩
      · by_contra hc
        exact hnx (hk x hc)
      · intro j hjR
        rw [← hfil] at hjR
        exact (Finset.mem_filter.mp hjR).2
    · rintro ⟨⟨hsum, hsupp⟩, hpos⟩
      refine ⟨⟨(Finset.sum_subset hRS fun x _ hnx => ?_).symm.trans hsum,
        fun j hj => hRS (hsupp j hj)⟩, ?_⟩
      · by_contra hc
        exact hnx (hsupp x hc)
      · ext j
        simp only [Finset.mem_filter]
        exact ⟨fun hj => hsupp j hj.2, fun hj => ⟨hRS hj, hpos j hj⟩⟩
  rw [multiTerm, hset]
  refine sum_congr rfl fun k hk => ?_
  have hsupp := (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hk).1).2
  rw [multinomial_restrict hRS k (fun j _ hj => hsupp j hj),
    prod_restrict B hRS k (fun j _ hj => hsupp j hj)]

/-- The multinomial expansion of a group of `moment_grouped`: the sum over
the tuples with support exactly `S` is the sum over the compositions of
`n` into positive parts indexed by `S`. -/
theorem surjSum_multinomial (S : Finset B.Place) (n : ℕ) :
    surjSum B S n = multiTerm B S n :=
  subset_sum_unique (fun R => surjSum B R n) (fun R => multiTerm B R n)
    (fun T => ((subset_pow B T n).symm).trans (multiTerm_sum B T n).symm) S

/-- The injective tuples lying over a subset of size `s` are exactly the
increasing enumeration of that subset composed with a permutation of
`Fin s`, so there are `s!` of them. -/
theorem card_injective_fiber {s : ℕ} {S : Finset B.Place} (hS : S.card = s) :
    (((univ : Finset (Fin s → B.Place)).filter (fun t => Function.Injective t)).filter
        (fun t => Finset.image t univ = S)).card = s.factorial := by
  have hmem : ∀ i : Fin s, S.orderEmbOfFin hS i ∈ S := fun i => S.orderEmbOfFin_mem hS i
  have hinj : Function.Injective (S.orderEmbOfFin hS) := (S.orderEmbOfFin hS).injective
  have hPhi : Function.Injective
      (fun σ : Equiv.Perm (Fin s) => fun i => S.orderEmbOfFin hS (σ i)) := by
    intro σ σ' h
    refine Equiv.ext fun i => ?_
    exact hinj (congrFun h i)
  have hkey : (((univ : Finset (Fin s → B.Place)).filter (fun t => Function.Injective t)).filter
      (fun t => Finset.image t univ = S))
      = Finset.image (fun σ : Equiv.Perm (Fin s) => fun i => S.orderEmbOfFin hS (σ i)) univ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨htinj, htim⟩
      have hsurj : ∀ i : Fin s, ∃ j : Fin s, S.orderEmbOfFin hS j = t i := by
        intro i
        have hx : t i ∈ S := by
          rw [← htim]
          exact Finset.mem_image_of_mem t (Finset.mem_univ i)
        have hx' : t i ∈ (S : Set B.Place) := by exact_mod_cast hx
        rw [← Finset.range_orderEmbOfFin S hS] at hx'
        exact hx'
      choose τ hτ using hsurj
      have hτinj : Function.Injective τ := by
        intro i i' h
        apply htinj
        rw [← hτ i, ← hτ i', h]
      refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτinj), ?_⟩
      funext i
      exact hτ i
    · rintro ⟨σ, rfl⟩
      have hcomp : Function.Injective (fun i => S.orderEmbOfFin hS (σ i)) :=
        hinj.comp σ.injective
      refine ⟨hcomp, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        exact hmem (σ i)
      · rw [Finset.card_image_of_injective _ hcomp, Finset.card_univ, Fintype.card_fin, hS]
  rw [hkey, Finset.card_image_of_injective _ hPhi, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]

/-- The subset-to-tuple bridge: a symmetric sum over the subsets of size
`s` is the sum over the injective tuples, divided by `s!`. -/
theorem sum_injective_image {s : ℕ} (g : Finset B.Place → ℝ) :
    (∑ t ∈ (univ : Finset (Fin s → B.Place)).filter (fun t => Function.Injective t),
        g (Finset.image t univ))
      = ∑ S ∈ Finset.powersetCard s (univ : Finset B.Place), (s.factorial : ℝ) * g S := by
  have hmaps : ∀ t ∈ (univ : Finset (Fin s → B.Place)).filter (fun t => Function.Injective t),
      Finset.image t univ ∈ Finset.powersetCard s (univ : Finset B.Place) := by
    intro t ht
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp ht).2, Finset.card_univ,
      Fintype.card_fin]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun S hS => ?_
  have hcard : S.card = s := (Finset.mem_powersetCard.mp hS).2
  have hcongr : ∀ t ∈ (((univ : Finset (Fin s → B.Place)).filter
      (fun t => Function.Injective t)).filter (fun t => Finset.image t univ = S)),
      g (Finset.image t univ) = g S := by
    intro t ht
    rw [(Finset.mem_filter.mp ht).2]
  rw [sum_congr rfl hcongr, Finset.sum_const, card_injective_fiber B hcard, nsmul_eq_mul]

/-- The choice-free extension of a composition on `Fin s` to the places,
along a tuple. -/
def extend {s : ℕ} (t : Fin s → B.Place) (c : Fin s → ℕ) : B.Place → ℕ :=
  fun j => ∑ r : Fin s, if t r = j then c r else 0

theorem extend_apply {s : ℕ} {t : Fin s → B.Place} (ht : Function.Injective t)
    (c : Fin s → ℕ) (r : Fin s) : extend B t c (t r) = c r := by
  have h0 : ∀ b ∈ (univ : Finset (Fin s)), b ≠ r → (if t b = t r then c b else 0) = 0 := by
    intro b _ hb
    simp only [ite_eq_right_iff]
    intro h
    exact absurd (ht h) hb
  rw [extend, Finset.sum_eq_single r h0 (fun h => absurd (Finset.mem_univ r) h), if_pos rfl]

theorem extend_zero {s : ℕ} (t : Fin s → B.Place) (c : Fin s → ℕ) {j : B.Place}
    (hj : j ∉ Finset.image t univ) : extend B t c j = 0 := by
  rw [extend]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hne : t r ≠ j := fun h => hj (h ▸ Finset.mem_image_of_mem t (Finset.mem_univ r))
  exact if_neg hne

/-- A multinomial coefficient is unchanged by reindexing its places along
an injective tuple. -/
theorem multinomial_reindex {s : ℕ} {t : Fin s → B.Place} (ht : Function.Injective t)
    (k : B.Place → ℕ) :
    Nat.multinomial (Finset.image t univ) k = Nat.multinomial univ (fun r => k (t r)) := by
  have hfac : ∏ j ∈ Finset.image t univ, Nat.factorial (k j)
      = ∏ r : Fin s, Nat.factorial (k (t r)) :=
    Finset.prod_image (fun x _ y _ h => ht h)
  have hsum : ∑ j ∈ Finset.image t univ, k j = ∑ r : Fin s, k (t r) :=
    Finset.sum_image (fun x _ y _ h => ht h)
  have h1 := Nat.multinomial_spec (Finset.image t univ) k
  have h2 := Nat.multinomial_spec (univ : Finset (Fin s)) (fun r => k (t r))
  rw [hfac, hsum, ← h2] at h1
  exact Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun i _ => Nat.factorial_pos _) h1

/-- The group over the image of an injective tuple, reindexed: the
compositions supported on the image correspond to the compositions on
`Fin s` with every part positive.  This is the shape a `nestedPrime`
has. -/
theorem multiTerm_reindex {s n : ℕ} {t : Fin s → B.Place} (ht : Function.Injective t) :
    multiTerm B (Finset.image t univ) n
      = ∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0),
          (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
            ∏ r, coordLog B.J (t r).val ^ c r := by
  rw [multiTerm]
  refine Finset.sum_nbij' (fun k => fun r => k (t r)) (fun c => extend B t c) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
    obtain ⟨hsum, -⟩ := Finset.mem_piAntidiag.mp hk1
    refine Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨?_, fun r _ => Finset.mem_univ r⟩,
      fun r => hk2 (t r) (Finset.mem_image_of_mem t (Finset.mem_univ r))⟩
    rw [← hsum]
    exact (Finset.sum_image (fun x _ y _ h => ht h)).symm
  · intro c hc
    obtain ⟨hc1, hc2⟩ := Finset.mem_filter.mp hc
    obtain ⟨hsum, -⟩ := Finset.mem_piAntidiag.mp hc1
    have hval : ∀ r : Fin s, extend B t c (t r) = c r := extend_apply B ht c
    refine Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.sum_image (fun x _ y _ h => ht h), ← hsum]
      exact Finset.sum_congr rfl fun r _ => hval r
    · intro j hj
      by_contra hc'
      exact hj (extend_zero B t c hc')
    · intro j hj
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hj
      show extend B t c (t r) ≠ 0
      rw [hval r]
      exact hc2 r
  · intro k hk
    obtain ⟨hk1, -⟩ := Finset.mem_filter.mp hk
    obtain ⟨-, hsupp⟩ := Finset.mem_piAntidiag.mp hk1
    funext j
    by_cases hj : j ∈ Finset.image t univ
    · obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hj
      exact extend_apply B ht (fun r => k (t r)) r
    · show extend B t (fun r => k (t r)) j = k j
      rw [extend_zero B t _ hj]
      by_contra hc'
      exact hj (hsupp j (Ne.symm hc'))
  · intro c _
    funext r
    exact extend_apply B ht c r
  · intro k hk
    rw [multinomial_reindex B ht k, Finset.prod_image (fun x _ y _ h => ht h)]

/-- Splitting a tuple into its head and its tail. -/
def consEquiv (α : Type) (n : ℕ) : (Fin (n+1) → α) ≃ α × (Fin n → α) where
  toFun f := (f 0, Fin.tail f)
  invFun p := Fin.cons p.1 p.2
  left_inv f := Fin.cons_self_tail f
  right_inv p := by simp

theorem sum_tuple_succ {α : Type} [Fintype α] {n : ℕ} (f : (Fin (n+1) → α) → ℝ) :
    ∑ t : Fin (n+1) → α, f t = ∑ a : α, ∑ t' : Fin n → α, f (Fin.cons a t') := by
  have h1 : ∑ t : Fin (n+1) → α, f t = ∑ p : α × (Fin n → α), f (Fin.cons p.1 p.2) := by
    refine Fintype.sum_equiv (consEquiv α n) _ _ fun t => ?_
    show f t = f (Fin.cons (t 0) (Fin.tail t))
    rw [Fin.cons_self_tail]
  rw [h1, Fintype.sum_prod_type]

/-- A nested prime sum written as one sum over tuples of places.  This is
the form in which the injective tuples of the assembly can be compared
with it. -/
theorem nestedPrime_tuple (C : Box) (F : ℝ → ℝ) : ∀ (s : ℕ) (c : Fin s → ℕ) (x : ℝ),
    nestedPrime C (List.ofFn c) F x
      = ∑ t : Fin s → C.Place,
          (∏ r, coordLog C.J (t r).val ^ (c r + 1) / (C.p (t r) - 1)) *
            F (x + ∑ r, coordLog C.J (t r).val) := by
  intro s
  induction s with
  | zero =>
      intro c x
      rw [List.ofFn_zero]
      simp [nestedPrime]
  | succ s ih =>
      intro c x
      rw [List.ofFn_succ]
      show ∑ j : C.Place, coordLog C.J j.val ^ (c 0 + 1) / (C.p j - 1) *
          nestedPrime C (List.ofFn (fun r => c r.succ)) F (x + coordLog C.J j.val) = _
      rw [sum_tuple_succ]
      refine sum_congr rfl fun j _ => ?_
      rw [ih (fun r => c r.succ), Finset.mul_sum]
      refine sum_congr rfl fun t' _ => ?_
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← add_assoc]
      ring

/-- Splitting a tuple at one of its coordinates. -/
def removeEquiv (α : Type) {s : ℕ} (q : Fin (s+1)) : (Fin (s+1) → α) ≃ α × (Fin s → α) where
  toFun f := (f q, Fin.removeNth q f)
  invFun p := q.insertNth p.1 p.2
  left_inv f := Fin.insertNth_self_removeNth q f
  right_inv p := by simp

theorem sum_tuple_remove {α : Type} [Fintype α] {s : ℕ} (q : Fin (s+1))
    (f : (Fin (s+1) → α) → ℝ) :
    ∑ t : Fin (s+1) → α, f t = ∑ a : α, ∑ t' : Fin s → α, f (q.insertNth a t') := by
  have h1 : ∑ t : Fin (s+1) → α, f t = ∑ p : α × (Fin s → α), f (q.insertNth p.1 p.2) := by
    refine Fintype.sum_equiv (removeEquiv α q) _ _ fun t => ?_
    show f t = f (q.insertNth (t q) (Fin.removeNth q t))
    rw [Fin.insertNth_self_removeNth]
  rw [h1, Fintype.sum_prod_type]

/-- A sum over tuples of a product over the coordinates is the product of
the coordinates' own sums. -/
theorem tuple_prod_sum {α : Type} [Fintype α] {s : ℕ} (w : Fin s → α → ℝ) :
    ∑ t : Fin s → α, ∏ q, w q (t q) = ∏ q, ∑ j : α, w q j := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- The same with one coordinate pinned: the pinned coordinate
contributes its own weight, the others their sums. -/
theorem pinned_prod_sum {α : Type} [Fintype α] {s : ℕ} (q : Fin (s+1))
    (w : Fin (s+1) → α → ℝ) (j : α) :
    ∑ t : Fin (s+1) → α, (if t q = j then ∏ r, w r (t r) else 0)
      = w q j * ∏ m : Fin s, ∑ x : α, w (q.succAbove m) x := by
  rw [sum_tuple_remove q]
  have hterm : ∀ a : α, (∑ t' : Fin s → α,
      (if (q.insertNth a t' : Fin (s+1) → α) q = j then
        ∏ r, w r ((q.insertNth a t' : Fin (s+1) → α) r) else 0))
      = (if a = j then w q a * ∏ m : Fin s, ∑ x : α, w (q.succAbove m) x else 0) := by
    intro a
    by_cases ha : a = j
    · have hL : ∀ t' : Fin s → α,
          (if (q.insertNth a t' : Fin (s+1) → α) q = j then
            ∏ r, w r ((q.insertNth a t' : Fin (s+1) → α) r) else 0)
          = w q a * ∏ m : Fin s, w (q.succAbove m) (t' m) := by
        intro t'
        simp only [Fin.insertNth_apply_same]
        rw [if_pos ha, Fin.prod_univ_succAbove _ q]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      rw [Finset.sum_congr rfl (fun t' _ => hL t'), ← Finset.mul_sum,
        tuple_prod_sum (fun m => w (q.succAbove m)), if_pos ha]
    · have hL : ∀ t' : Fin s → α,
          (if (q.insertNth a t' : Fin (s+1) → α) q = j then
            ∏ r, w r ((q.insertNth a t' : Fin (s+1) → α) r) else 0) = 0 := by
        intro t'
        simp only [Fin.insertNth_apply_same]
        rw [if_neg ha]
      rw [Finset.sum_congr rfl (fun t' _ => hL t'), Finset.sum_const_zero, if_neg ha]
  rw [Finset.sum_congr rfl (fun a _ => hterm a)]
  simp

/-- Two coordinates forced to agree: the merged level contributes the sum
of the two weights' product, and every other level at most its bound.
This is what makes a tuple of places with a repeat negligible. -/
theorem pair_prod_bound {α : Type} [Fintype α] {s : ℕ} (w : Fin (s+2) → α → ℝ)
    (hw : ∀ q x, 0 ≤ w q x) {W : ℝ} (hW : ∀ q, ∑ x : α, w q x ≤ W)
    {r r' : Fin (s+2)} (hne : r ≠ r') :
    ∑ t : Fin (s+2) → α, (if t r = t r' then ∏ q, w q (t q) else 0)
      ≤ (∑ j : α, w r' j * w r j) * W ^ s := by
  have hW0 : 0 ≤ W := (Finset.sum_nonneg fun x _ => hw r x).trans (hW r)
  obtain ⟨m₀, hm₀⟩ := Fin.exists_succAbove_eq hne
  have hstep : ∀ j : α,
      (∑ t : Fin (s+2) → α, (if t r' = j then (if t r = j then ∏ q, w q (t q) else 0) else 0))
        ≤ w r' j * (w r j * W ^ s) := by
    intro j
    set v : Fin (s+2) → α → ℝ :=
      fun q x => if q = r then (if x = j then w q x else 0) else w q x with hvdef
    have hvnn : ∀ q x, 0 ≤ v q x := by
      intro q x
      simp only [hvdef]
      split
      · split
        · exact hw q x
        · exact le_rfl
      · exact hw q x
    have hv : ∀ t : Fin (s+2) → α,
        (if t r = j then ∏ q, w q (t q) else 0) = ∏ q, v q (t q) := by
      intro t
      by_cases htr : t r = j
      · rw [if_pos htr]
        refine Finset.prod_congr rfl fun q _ => ?_
        by_cases hq : q = r
        · subst hq
          simp only [hvdef, if_pos rfl, if_pos htr]
        · simp only [hvdef, if_neg hq]
      · rw [if_neg htr]
        refine (Finset.prod_eq_zero (Finset.mem_univ r) ?_).symm
        simp only [hvdef, if_pos rfl, if_neg htr]
    rw [Finset.sum_congr rfl (fun t _ => by rw [hv t]), pinned_prod_sum r' v j]
    have hvr' : v r' j = w r' j := by
      simp only [hvdef, if_neg (Ne.symm hne)]
    have hg0 : ∑ x : α, v (r'.succAbove m₀) x = w r j := by
      rw [hm₀]
      simp [hvdef]
    have hgle : ∀ m ∈ (univ : Finset (Fin (s+1))).erase m₀,
        ∑ x : α, v (r'.succAbove m) x ≤ W := by
      intro m hm
      have hmne : r'.succAbove m ≠ r := by
        rw [← hm₀]
        exact fun hc => (Finset.ne_of_mem_erase hm) (Fin.succAbove_right_injective hc)
      have hvv : ∑ x : α, v (r'.succAbove m) x = ∑ x : α, w (r'.succAbove m) x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [hvdef, if_neg hmne]
      rw [hvv]
      exact hW _
    have hprod : ∏ m : Fin (s+1), ∑ x : α, v (r'.succAbove m) x ≤ w r j * W ^ s := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m₀), hg0]
      refine mul_le_mul_of_nonneg_left ?_ (hw r j)
      calc ∏ m ∈ (univ : Finset (Fin (s+1))).erase m₀, ∑ x : α, v (r'.succAbove m) x
          ≤ ∏ _m ∈ (univ : Finset (Fin (s+1))).erase m₀, W :=
            Finset.prod_le_prod (fun m _ => Finset.sum_nonneg fun x _ => hvnn _ x) hgle
        _ = W ^ s := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ m₀),
              Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    rw [hvr']
    exact mul_le_mul_of_nonneg_left hprod (hw r' j)
  have hsplit : ∑ t : Fin (s+2) → α, (if t r = t r' then ∏ q, w q (t q) else 0)
      = ∑ j : α, ∑ t : Fin (s+2) → α,
          (if t r' = j then (if t r = j then ∏ q, w q (t q) else 0) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp
  rw [hsplit, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  exact (hstep j).trans_eq (by ring)

/-- The tuples that repeat a coordinate contribute at most the number of
pairs times the merged level's sum: each non-injective tuple is counted
by at least one pair of coordinates forced to agree. -/
theorem non_injective_bound {α : Type} [Fintype α] {s : ℕ}
    (w : Fin (s+2) → α → ℝ) (hw : ∀ q x, 0 ≤ w q x) {W : ℝ} (hW : ∀ q, ∑ x : α, w q x ≤ W)
    {D : ℝ} (hD : ∀ q q' : Fin (s+2), ∑ j : α, w q' j * w q j ≤ D) :
    ∑ t ∈ (univ : Finset (Fin (s+2) → α)).filter (fun t => ¬ Function.Injective t),
        ∏ q, w q (t q)
      ≤ (((s+2) * (s+2) : ℕ) : ℝ) * (D * W ^ s) := by
  have hW0 : 0 ≤ W := (Finset.sum_nonneg fun x _ => hw 0 x).trans (hW 0)
  have hD0 : 0 ≤ D :=
    (Finset.sum_nonneg fun j _ => mul_nonneg (hw 0 j) (hw 0 j)).trans (hD 0 0)
  set pairs : Finset (Fin (s+2) × Fin (s+2)) := univ.filter (fun p => p.1 ≠ p.2) with hpairs
  have hnn : ∀ (t : Fin (s+2) → α) (p : Fin (s+2) × Fin (s+2)),
      0 ≤ (if t p.1 = t p.2 then ∏ q, w q (t q) else 0) := by
    intro t p
    by_cases hp : t p.1 = t p.2
    · rw [if_pos hp]
      exact Finset.prod_nonneg fun q _ => hw q (t q)
    · rw [if_neg hp]
  have hstepA : ∀ t ∈ (univ : Finset (Fin (s+2) → α)).filter
      (fun t => ¬ Function.Injective t),
      ∏ q, w q (t q) ≤ ∑ p ∈ pairs, (if t p.1 = t p.2 then ∏ q, w q (t q) else 0) := by
    intro t ht
    obtain ⟨r, r', heq, hne⟩ := Function.not_injective_iff.mp (Finset.mem_filter.mp ht).2
    have hmem : (r, r') ∈ pairs := by
      rw [hpairs]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hle := Finset.single_le_sum
      (f := fun p : Fin (s+2) × Fin (s+2) => if t p.1 = t p.2 then ∏ q, w q (t q) else 0)
      (fun p _ => hnn t p) hmem
    have hle2 : (if t r = t r' then ∏ q, w q (t q) else 0)
        ≤ ∑ p ∈ pairs, (if t p.1 = t p.2 then ∏ q, w q (t q) else 0) := hle
    rwa [if_pos heq] at hle2
  calc ∑ t ∈ (univ : Finset (Fin (s+2) → α)).filter (fun t => ¬ Function.Injective t),
        ∏ q, w q (t q)
      ≤ ∑ t ∈ (univ : Finset (Fin (s+2) → α)).filter (fun t => ¬ Function.Injective t),
          ∑ p ∈ pairs, (if t p.1 = t p.2 then ∏ q, w q (t q) else 0) :=
        Finset.sum_le_sum hstepA
    _ ≤ ∑ t : Fin (s+2) → α, ∑ p ∈ pairs, (if t p.1 = t p.2 then ∏ q, w q (t q) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun t _ _ => Finset.sum_nonneg fun p _ => hnn t p)
    _ = ∑ p ∈ pairs, ∑ t : Fin (s+2) → α, (if t p.1 = t p.2 then ∏ q, w q (t q) else 0) :=
        Finset.sum_comm
    _ ≤ ∑ _p ∈ pairs, D * W ^ s := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hne : p.1 ≠ p.2 := by
          rw [hpairs] at hp
          exact (Finset.mem_filter.mp hp).2
        exact (pair_prod_bound w hw hW hne).trans
          (mul_le_mul_of_nonneg_right (hD p.1 p.2) (pow_nonneg hW0 s))
    _ = (pairs.card : ℝ) * (D * W ^ s) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((s+2) * (s+2) : ℕ) : ℝ) * (D * W ^ s) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hD0 (pow_nonneg hW0 s))
        have hcard : pairs.card ≤ (s+2) * (s+2) := by
          calc pairs.card ≤ (univ : Finset (Fin (s+2) × Fin (s+2))).card :=
                Finset.card_filter_le _ _
            _ = (s+2) * (s+2) := by
                rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        exact_mod_cast hcard

/-- A test vanishing from `a` on.  `Rank.Test` gives this for `Rank.J a g`. -/
def VanishPast (a : ℝ) (F : ℝ → ℝ) : Prop := ∀ x, a ≤ x → F x = 0

theorem shiftPow_vanishPast {a : ℝ} (ha : 0 < a) {F : ℝ → ℝ}
    (hF : VanishPast a F) (c : ℕ) : VanishPast a (shiftPow a c F) := by
  intro x hx
  have hz : ∀ t ∈ Set.uIcc (0:ℝ) a, t^c * F (x + t) = 0 := by
    intro t ht
    rw [Set.uIcc_of_le ha.le] at ht
    rw [hF (x + t) (hx.trans (le_add_of_nonneg_right ht.1)), mul_zero]
  rw [shiftPow, intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]

/-- The iterated shift average. -/
def iterAvg (a : ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, F => F
  | (j+1), F => shiftPow a 0 (iterAvg a j F)

theorem iterAvg_shift (a : ℝ) : ∀ (j : ℕ) (F : ℝ → ℝ),
    iterAvg a j (shiftPow a 0 F) = iterAvg a (j+1) F := by
  intro j
  induction j with
  | zero => intro F; rfl
  | succ j ih =>
      intro F
      show shiftPow a 0 (iterAvg a j (shiftPow a 0 F)) = shiftPow a 0 (iterAvg a (j+1) F)
      rw [ih F]

/-- One integration by parts: a power weight at a level costs one more
average and a factor.  The boundary term vanishes because the average of
a test vanishing from `a` on again vanishes from `a` on. -/
theorem shiftPow_succ_avg {a : ℝ} (ha : 0 < a) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hV : VanishPast a F) (c : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    shiftPow a (c+1) F x = ((c:ℝ)+1) * shiftPow a c (shiftPow a 0 F) x := by
  have hc : Continuous F := hF.continuous
  have hd : ∀ y : ℝ, HasDerivAt (shiftPow a 0 F) (F (y + a) - F y) y := by
    intro y
    have he : shiftPow a 0 F = fun z => antideriv F (z + a) - antideriv F z :=
      funext fun z => shiftPow_zero hc a z
    rw [he]
    simpa using ((antideriv_hasDeriv hc (y + a)).comp y
      ((hasDerivAt_id y).add_const a)).sub (antideriv_hasDeriv hc y)
  have hu : ∀ t ∈ Set.uIcc (0:ℝ) a,
      HasDerivAt (fun t : ℝ => t^(c+1)) (((c:ℝ)+1) * t^c) t := by
    intro t _
    simpa using hasDerivAt_pow (c+1) t
  have hv : ∀ t ∈ Set.uIcc (0:ℝ) a,
      HasDerivAt (fun t : ℝ => -shiftPow a 0 F (x + t)) (F (x + t)) t := by
    intro t ht
    rw [Set.uIcc_of_le ha.le] at ht
    have hxt : (0:ℝ) ≤ x + t := add_nonneg hx ht.1
    have hzero : F (x + t + a) = 0 := hV _ (by linarith)
    have hstep := ((hd (x + t)).comp t ((hasDerivAt_id t).const_add x)).neg
    simp only [hzero, zero_sub, neg_neg, mul_one] at hstep
    exact hstep
  have hu' : IntervalIntegrable (fun t : ℝ => ((c:ℝ)+1) * t^c) MeasureTheory.volume 0 a :=
    (continuous_const.mul (continuous_pow c)).intervalIntegrable _ _
  have hv' : IntervalIntegrable (fun t : ℝ => F (x + t)) MeasureTheory.volume 0 a :=
    (hc.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hip := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hbd : shiftPow a 0 F (x + a) = 0 :=
    shiftPow_vanishPast ha hV 0 (x + a) (by linarith)
  rw [shiftPow]
  rw [hip, hbd, zero_pow (Nat.succ_ne_zero c)]
  simp only [neg_zero, mul_zero, zero_mul, sub_zero, zero_sub]
  rw [shiftPow, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  show -(((c:ℝ)+1) * t^c * -shiftPow a 0 F (x + t))
    = ((c:ℝ)+1) * (t^c * shiftPow a 0 F (x + t))
  ring

/-- A power weight at a level is a factorial times that many averages. -/
theorem shiftPow_eq_iterAvg {a : ℝ} (ha : 0 < a) : ∀ (c : ℕ) (F : ℝ → ℝ),
    ContDiff ℝ ∞ F → VanishPast a F → ∀ x : ℝ, 0 ≤ x →
      shiftPow a c F x = (c.factorial : ℝ) * iterAvg a (c+1) F x := by
  intro c
  induction c with
  | zero =>
      intro F _ _ x _
      show shiftPow a 0 F x = _
      rw [Nat.factorial_zero, Nat.cast_one, one_mul]
      rfl
  | succ c ih =>
      intro F hF hV x hx
      rw [shiftPow_succ_avg ha hF hV c hx,
        ih (shiftPow a 0 F) (shiftPow_smooth a 0 F hF) (shiftPow_vanishPast ha hV 0) x hx,
        iterAvg_shift a (c+1) F, Nat.factorial_succ]
      push_cast
      ring

theorem iterAvg_add (a : ℝ) : ∀ (i j : ℕ) (F : ℝ → ℝ),
    iterAvg a i (iterAvg a j F) = iterAvg a (i+j) F := by
  intro i
  induction i with
  | zero =>
      intro j F
      rw [Nat.zero_add]
      rfl
  | succ i ih =>
      intro j F
      rw [Nat.succ_add]
      show shiftPow a 0 (iterAvg a i (iterAvg a j F)) = shiftPow a 0 (iterAvg a (i+j) F)
      rw [ih j F]

theorem iterAvg_congr {a : ℝ} (ha : 0 < a) : ∀ (j : ℕ) {H₁ H₂ : ℝ → ℝ},
    (∀ y, 0 ≤ y → H₁ y = H₂ y) → ∀ x : ℝ, 0 ≤ x →
      iterAvg a j H₁ x = iterAvg a j H₂ x := by
  intro j
  induction j with
  | zero => intro H₁ H₂ h x hx; exact h x hx
  | succ j ih =>
      intro H₁ H₂ h x hx
      show shiftPow a 0 (iterAvg a j H₁) x = shiftPow a 0 (iterAvg a j H₂) x
      rw [shiftPow, shiftPow]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le ha.le] at ht
      show t^0 * iterAvg a j H₁ (x+t) = t^0 * iterAvg a j H₂ (x+t)
      rw [ih h (x+t) (add_nonneg hx ht.1)]

theorem iterAvg_smul (a C : ℝ) : ∀ (j : ℕ) (H : ℝ → ℝ) (x : ℝ),
    iterAvg a j (fun y => C * H y) x = C * iterAvg a j H x := by
  intro j
  induction j with
  | zero => intro H x; rfl
  | succ j ih =>
      intro H x
      show shiftPow a 0 (iterAvg a j (fun y => C * H y)) x
        = C * shiftPow a 0 (iterAvg a j H) x
      rw [shiftPow, shiftPow, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      show t^0 * iterAvg a j (fun y => C * H y) (x+t) = C * (t^0 * iterAvg a j H (x+t))
      rw [ih H (x+t)]
      ring

theorem nestedInt_vanishPast {a : ℝ} (ha : 0 < a) {F : ℝ → ℝ} (hV : VanishPast a F) :
    ∀ cs : List ℕ, VanishPast a (nestedInt a cs F) := by
  intro cs
  induction cs with
  | nil => exact hV
  | cons c cs ih => exact shiftPow_vanishPast ha ih c

/-- The iterated shift integral of a composition is a product of
factorials times that many plain averages.  Every power weight is traded
for averages by `shiftPow_eq_iterAvg`, so a composition of `n` into
positive parts always lands on the same `n`-fold average, with only the
factorials telling the compositions apart.  This is what makes the
cancellation at the orders two and above a statement about numbers. -/
theorem nestedInt_factorial {a : ℝ} (ha : 0 < a) : ∀ (cs : List ℕ),
    (∀ c ∈ cs, 1 ≤ c) → ∀ (F : ℝ → ℝ), ContDiff ℝ ∞ F → VanishPast a F →
      ∀ x : ℝ, 0 ≤ x →
        nestedInt a (cs.map (fun c => c - 1)) F x
          = (cs.map (fun c => (((c-1).factorial : ℕ) : ℝ))).prod * iterAvg a cs.sum F x := by
  intro cs
  induction cs with
  | nil =>
      intro _ F _ _ x _
      show F x = (List.map (fun c => (((c-1).factorial : ℕ) : ℝ)) []).prod *
        iterAvg a (List.sum []) F x
      simp only [List.map_nil, List.prod_nil, List.sum_nil, one_mul]
      rfl
  | cons c cs ih =>
      intro hpos F hF hV x hx
      have hc1 : 1 ≤ c := hpos c (List.mem_cons_self)
      have hH : ContDiff ℝ ∞ (nestedInt a (cs.map (fun c => c - 1)) F) :=
        nestedInt_smooth a _ F hF
      have hHV : VanishPast a (nestedInt a (cs.map (fun c => c - 1)) F) :=
        nestedInt_vanishPast ha hV _
      have hstep : nestedInt a ((c :: cs).map (fun c => c - 1)) F x
          = shiftPow a (c-1) (nestedInt a (cs.map (fun c => c - 1)) F) x := rfl
      rw [hstep, shiftPow_eq_iterAvg ha (c-1) _ hH hHV x hx,
        Nat.sub_add_cancel hc1]
      have hcong : iterAvg a c (nestedInt a (cs.map (fun c => c - 1)) F) x
          = iterAvg a c (fun y => (cs.map (fun c => (((c-1).factorial : ℕ) : ℝ))).prod *
              iterAvg a cs.sum F y) x := by
        refine iterAvg_congr ha c (fun y hy => ?_) x hx
        exact ih (fun d hd => hpos d (List.mem_cons_of_mem _ hd)) F hF hV y hy
      rw [hcong, iterAvg_smul a _ c _ x, iterAvg_add a c cs.sum F, List.sum_cons,
        List.map_cons, List.prod_cons]
      ring

/-- The compositions of `n` into `s` positive parts, weighted by the
reciprocals of the parts.  This is the number that multiplies the common
iterated average. -/
def compSum (s n : ℕ) : ℝ :=
  ∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0),
    ∏ r, (1 / (c r : ℝ))

theorem compSum_eq_zero {s n : ℕ} (h : n < s) : compSum s n = 0 := by
  rw [compSum]
  refine Finset.sum_eq_zero fun c hc => ?_
  exfalso
  obtain ⟨hc1, hc2⟩ := Finset.mem_filter.mp hc
  have hsum : ∑ r : Fin s, c r = n := (Finset.mem_piAntidiag.mp hc1).1
  have hge : s ≤ ∑ r : Fin s, c r := by
    calc s = ∑ _r : Fin s, 1 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ ∑ r : Fin s, c r :=
          Finset.sum_le_sum fun r _ => Nat.one_le_iff_ne_zero.mpr (hc2 r)
  omega

theorem compSum_zero_zero : compSum 0 0 = 1 := by
  rw [compSum]
  have hset : (Finset.piAntidiag (univ : Finset (Fin 0)) 0).filter (fun c => ∀ r, c r ≠ 0)
      = {fun _ => 0} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_singleton]
    constructor
    · intro _
      funext r
      exact absurd r.2 (by omega)
    · intro h
      refine ⟨⟨by simp, fun i _ => Finset.mem_univ i⟩, fun r => absurd r.2 (by omega)⟩
  rw [hset, Finset.sum_singleton]
  simp

/-- Peeling one coordinate of a composition: the part removed is free
between 1 and `n`, and the rest is a composition of what is left. -/
theorem comp_peel_at {s n : ℕ} (q : Fin (s+1)) :
    ∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin (s+1))) n).filter (fun c => ∀ r, c r ≠ 0),
        ∏ m : Fin s, (1 / ((c (q.succAbove m) : ℕ) : ℝ))
      = ∑ j ∈ Finset.range n, compSum s j := by
  rw [show (∑ j ∈ Finset.range n, compSum s j) = _ from
    Finset.sum_congr rfl (fun j _ => by rw [compSum]),
    Finset.sum_sigma' (Finset.range n)
      (fun j => (Finset.piAntidiag (univ : Finset (Fin s)) j).filter (fun c' => ∀ r, c' r ≠ 0))
      (fun _ c' => ∏ r, (1 / (c' r : ℝ)))]
  refine Finset.sum_nbij'
    (i := fun c => (⟨∑ m : Fin s, c (q.succAbove m), fun m => c (q.succAbove m)⟩ :
      (_ : ℕ) × (Fin s → ℕ)))
    (j := fun p => q.insertNth (n - p.1) p.2) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    obtain ⟨hc1, hc2⟩ := Finset.mem_filter.mp hc
    have hsum : ∑ r : Fin (s+1), c r = n := (Finset.mem_piAntidiag.mp hc1).1
    have hsplit : ∑ r : Fin (s+1), c r = c q + ∑ m : Fin s, c (q.succAbove m) :=
      Fin.sum_univ_succAbove (fun r => c r) q
    have hq1 : 1 ≤ c q := Nat.one_le_iff_ne_zero.mpr (hc2 q)
    refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · show ∑ m : Fin s, c (q.succAbove m) < n
      omega
    · exact Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨rfl, fun i _ => Finset.mem_univ i⟩,
        fun m => hc2 _⟩
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hp3, hp4⟩ := Finset.mem_filter.mp hp2
    have hj : p.1 < n := Finset.mem_range.mp hp1
    have hsum : ∑ r : Fin s, p.2 r = p.1 := (Finset.mem_piAntidiag.mp hp3).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨?_, fun i _ => Finset.mem_univ i⟩, ?_⟩
    · have hsplit : ∑ r : Fin (s+1), (q.insertNth (n - p.1) p.2 : Fin (s+1) → ℕ) r
          = (q.insertNth (n - p.1) p.2 : Fin (s+1) → ℕ) q
            + ∑ m : Fin s, (q.insertNth (n - p.1) p.2 : Fin (s+1) → ℕ) (q.succAbove m) :=
        Fin.sum_univ_succAbove _ q
      rw [hsplit]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      omega
    · intro r
      by_cases hr : r = q
      · subst hr
        simp only [Fin.insertNth_apply_same]
        omega
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hr
        simp only [Fin.insertNth_apply_succAbove]
        exact hp4 m
  · intro c hc
    obtain ⟨hc1, hc2⟩ := Finset.mem_filter.mp hc
    have hsum : ∑ r : Fin (s+1), c r = n := (Finset.mem_piAntidiag.mp hc1).1
    have hsplit : ∑ r : Fin (s+1), c r = c q + ∑ m : Fin s, c (q.succAbove m) :=
      Fin.sum_univ_succAbove (fun r => c r) q
    show q.insertNth (n - ∑ m : Fin s, c (q.succAbove m)) (fun m => c (q.succAbove m)) = c
    have hcq : n - ∑ m : Fin s, c (q.succAbove m) = c q := by omega
    rw [hcq]
    exact Fin.insertNth_self_removeNth q c
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
    have hsum : ∑ r : Fin s, p.2 r = p.1 :=
      (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hp2).1).1
    show (⟨∑ m : Fin s, (q.insertNth (n - p.1) p.2 : Fin (s+1) → ℕ) (q.succAbove m),
      fun m => (q.insertNth (n - p.1) p.2 : Fin (s+1) → ℕ) (q.succAbove m)⟩ :
        (_ : ℕ) × (Fin s → ℕ)) = p
    simp only [Fin.insertNth_apply_succAbove, hsum]
  · intro c _
    rfl

/-- Multiplying by `n` lets one part be peeled off every composition at
once, and the `s` that appears cancels the `1/s!` in the alternating sum.
This is the coefficient form of the differential equation satisfied by
`exp(log(1-x))`. -/
theorem comp_mul (s n : ℕ) :
    (n : ℝ) * compSum (s+1) n = ((s:ℝ)+1) * ∑ j ∈ Finset.range n, compSum s j := by
  have hterm : ∀ c ∈ (Finset.piAntidiag (univ : Finset (Fin (s+1))) n).filter
      (fun c => ∀ r, c r ≠ 0),
      (n : ℝ) * ∏ r, (1 / (c r : ℝ))
        = ∑ q : Fin (s+1), ∏ m : Fin s, (1 / ((c (q.succAbove m) : ℕ) : ℝ)) := by
    intro c hc
    obtain ⟨hc1, hc2⟩ := Finset.mem_filter.mp hc
    have hsum : ∑ r : Fin (s+1), c r = n := (Finset.mem_piAntidiag.mp hc1).1
    have hstep : ∀ q : Fin (s+1), ((c q : ℝ)) * ∏ r, (1 / (c r : ℝ))
        = ∏ m : Fin s, (1 / ((c (q.succAbove m) : ℕ) : ℝ)) := by
      intro q
      rw [Fin.prod_univ_succAbove (fun r => (1 / (c r : ℝ))) q, ← mul_assoc]
      have hq : ((c q : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (hc2 q)
      rw [mul_one_div, div_self hq, one_mul]
    rw [← hsum]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => hstep q
  rw [compSum, Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun q (_ : q ∈ (univ : Finset (Fin (s+1)))) => comp_peel_at q),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem compSum_zero_right {n : ℕ} (h : 0 < n) : compSum 0 n = 0 := by
  rw [compSum]
  refine Finset.sum_eq_zero fun c hc => ?_
  exfalso
  have hsum : ∑ r : Fin 0, c r = n :=
    (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hc).1).1
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
  omega

/-- The alternating sum over the number of parts.  This is the number by
which the common iterated average is multiplied in the limit of the
`n`-th moment. -/
def cancelSeq (n : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (n+1), ((-1:ℝ)^s / s.factorial) * compSum s n

theorem cancelSeq_range {N n : ℕ} (h : n + 1 ≤ N) :
    ∑ s ∈ Finset.range N, ((-1:ℝ)^s / s.factorial) * compSum s n = cancelSeq n := by
  rw [cancelSeq]
  refine (Finset.sum_subset (Finset.range_subset.mpr h) fun s hs hs' => ?_).symm
  rw [compSum_eq_zero (by simpa using Nat.lt_of_succ_le (by simpa using hs')), mul_zero]

theorem cancelSeq_zero : cancelSeq 0 = 1 := by
  rw [cancelSeq, Finset.sum_range_one, compSum_zero_zero]
  norm_num

theorem cancelSeq_mul (n : ℕ) :
    (n : ℝ) * cancelSeq n = - ∑ j ∈ Finset.range n, cancelSeq j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [cancelSeq, Finset.mul_sum,
    Finset.sum_range_succ' (fun s => (n:ℝ) * (((-1:ℝ)^s / (s.factorial : ℕ)) * compSum s n)) n,
    compSum_zero_right hn]
  have hterm : ∀ s' ∈ Finset.range n,
      (n:ℝ) * (((-1:ℝ)^(s'+1) / ((s'+1).factorial : ℕ)) * compSum (s'+1) n)
        = (-1) * (((-1:ℝ)^s' / (s'.factorial : ℕ)) * ∑ j ∈ Finset.range n, compSum s' j) := by
    intro s' _
    have h1 : (n:ℝ) * compSum (s'+1) n = ((s':ℝ)+1) * ∑ j ∈ Finset.range n, compSum s' j :=
      comp_mul s' n
    have hf : ((s'.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr s'.factorial_ne_zero
    have hs : ((s':ℝ)+1) ≠ 0 := by positivity
    calc (n:ℝ) * (((-1:ℝ)^(s'+1) / ((s'+1).factorial : ℕ)) * compSum (s'+1) n)
        = ((-1:ℝ)^(s'+1) / ((s'+1).factorial : ℕ)) * ((n:ℝ) * compSum (s'+1) n) := by ring
      _ = ((-1:ℝ)^(s'+1) / ((s'+1).factorial : ℕ)) *
            (((s':ℝ)+1) * ∑ j ∈ Finset.range n, compSum s' j) := by rw [h1]
      _ = (-1) * (((-1:ℝ)^s' / (s'.factorial : ℕ)) * ∑ j ∈ Finset.range n, compSum s' j) := by
            rw [Nat.factorial_succ, pow_succ]
            push_cast
            field_simp
            ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, neg_one_mul]
  have hzero : (n:ℝ) * (((-1:ℝ)^0 / ((Nat.factorial 0 : ℕ) : ℝ)) * 0) = 0 := by norm_num
  rw [hzero, add_zero, neg_inj]
  rw [Finset.sum_congr rfl (fun s' (_ : s' ∈ Finset.range n) =>
    Finset.mul_sum (Finset.range n) (fun j => compSum s' j) ((-1:ℝ)^s' / (s'.factorial : ℕ))),
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun j hj =>
    cancelSeq_range (Nat.succ_le_of_lt (Finset.mem_range.mp hj))

theorem cancelSeq_one : cancelSeq 1 = -1 := by
  have h := cancelSeq_mul 1
  rw [Finset.sum_range_one, cancelSeq_zero] at h
  simpa using h

theorem cancel_partial {n : ℕ} (h : 2 ≤ n) (F : ℕ → ℝ) (h0 : F 0 = 1) (h1 : F 1 = -1)
    (hz : ∀ j, 2 ≤ j → j < n → F j = 0) : ∑ j ∈ Finset.range n, F j = 0 := by
  induction n, h using Nat.le_induction with
  | base => rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1]; ring
  | succ m hm ih =>
      rw [Finset.sum_range_succ, ih (fun j hj2 hjm => hz j hj2 (by omega)),
        hz m (by omega) (by omega)]
      ring

/-- The cancellation: the alternating sum over the number of parts is the
coefficient sequence of `exp(log(1-x)) = 1-x`.  It is one at the order
zero, minus one at the order one, and zero at every higher order -- which
is exactly `DiffTrace.sourceTest`. -/
theorem cancelSeq_eq (n : ℕ) :
    cancelSeq n = if n = 0 then 1 else if n = 1 then -1 else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simpa using cancelSeq_zero
    | 1 => simpa using cancelSeq_one
    | (m+2) =>
        have hsum : ∑ j ∈ Finset.range (m+2), cancelSeq j = 0 := by
          refine cancel_partial (by omega) cancelSeq cancelSeq_zero cancelSeq_one ?_
          intro j h2 hj
          rw [ih j hj, if_neg (by omega : j ≠ 0), if_neg (by omega : j ≠ 1)]
        have hmul := cancelSeq_mul (m+2)
        rw [hsum, neg_zero] at hmul
        have hne : (((m+2 : ℕ)) : ℝ) ≠ 0 := by
          push_cast
          positivity
        rw [if_neg (by omega : m+2 ≠ 0), if_neg (by omega : m+2 ≠ 1)]
        exact (mul_eq_zero.mp hmul).resolve_left hne

theorem nestedPrime_sub (C : Box) (F₁ F₂ : ℝ → ℝ) : ∀ (cs : List ℕ) (x : ℝ),
    nestedPrime C cs (fun y => F₁ y - F₂ y) x
      = nestedPrime C cs F₁ x - nestedPrime C cs F₂ x := by
  intro cs
  induction cs with
  | nil => intro x; rfl
  | cons c cs ih =>
      intro x
      show (∑ j : C.Place, coordLog C.J j.val ^ (c+1) / (C.p j - 1) *
            nestedPrime C cs (fun y => F₁ y - F₂ y) (x + coordLog C.J j.val))
        = (∑ j : C.Place, coordLog C.J j.val ^ (c+1) / (C.p j - 1) *
            nestedPrime C cs F₁ (x + coordLog C.J j.val))
          - ∑ j : C.Place, coordLog C.J j.val ^ (c+1) / (C.p j - 1) *
            nestedPrime C cs F₂ (x + coordLog C.J j.val)
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        rw [ih (x + coordLog C.J j.val)]; ring

/-- The bound of `nestedPrime_abs_le` needing control only from zero on,
which is all the shifted arguments ever reach. -/
theorem nestedPrime_abs_le_nonneg (C : Box) {F : ℝ → ℝ} {M w : ℝ}
    (hF : ∀ y, 0 ≤ y → |F y| ≤ M) (hw : 0 ≤ w) :
    ∀ (cs : List ℕ), (∀ c ∈ cs, (∑ j : C.Place,
        coordLog C.J j.val ^ (c+1) / (C.p j - 1)) ≤ w) →
      ∀ x : ℝ, 0 ≤ x → |nestedPrime C cs F x| ≤ w ^ cs.length * M := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hF 0 le_rfl)
  intro cs
  induction cs with
  | nil =>
      intro _ x hx
      simpa using hF x hx
  | cons c cs ih =>
      intro hlev x hx
      have hwnn : ∀ j : C.Place, (0:ℝ) ≤ coordLog C.J j.val ^ (c+1) / (C.p j - 1) :=
        fun j => div_nonneg (pow_nonneg (coordLog_place_nonneg C j) _) (place_sub_pos C j).le
      have hrec : ∀ j : C.Place, |nestedPrime C cs F (x + coordLog C.J j.val)|
          ≤ w ^ cs.length * M :=
        fun j => ih (fun c' hc' => hlev c' (List.mem_cons_of_mem _ hc')) _
          (add_nonneg hx (coordLog_place_nonneg C j))
      show |∑ j : C.Place, coordLog C.J j.val ^ (c+1) / (C.p j - 1) *
          nestedPrime C cs F (x + coordLog C.J j.val)| ≤ _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hstep : ∀ j ∈ (univ : Finset C.Place),
          |coordLog C.J j.val ^ (c+1) / (C.p j - 1) *
            nestedPrime C cs F (x + coordLog C.J j.val)|
          ≤ coordLog C.J j.val ^ (c+1) / (C.p j - 1) * (w ^ cs.length * M) := by
        intro j _
        rw [abs_mul, abs_of_nonneg (hwnn j)]
        exact mul_le_mul_of_nonneg_left (hrec j) (hwnn j)
      refine (sum_le_sum hstep).trans ?_
      rw [← Finset.sum_mul, List.length_cons, pow_succ]
      calc (∑ j : C.Place, coordLog C.J j.val ^ (c+1) / (C.p j - 1)) * (w ^ cs.length * M)
          ≤ w * (w ^ cs.length * M) :=
            mul_le_mul_of_nonneg_right (hlev c List.mem_cons_self)
              (mul_nonneg (pow_nonneg hw _) hM)
        _ = w ^ cs.length * w * M := by ring

theorem jay_vanishPast {a : ℝ} {g : ℝ → ℝ} (hg : Rank.Test a g) :
    VanishPast a (Rank.J a g) := by
  intro x hx
  obtain ⟨-, c, hc, hz⟩ := hg
  show (∫ y in x..a, g y) = 0
  have hzero : ∀ t ∈ Set.uIcc x a, g t = 0 := by
    intro t ht
    rw [Set.uIcc_of_ge hx] at ht
    exact hz t (le_trans hc.le ht.1)
  rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]

/-- Past `a` the shifted test is already zero on every atom, so the inner
average vanishes there too. -/
theorem eval_vanish_of_on {A : Atoms} {a : ℝ} (hA : A.On a) {g : ℝ → ℝ} {c : ℝ}
    (hc : c < a) (hz : ∀ x, c ≤ x → g x = 0) {y : ℝ} (hy : a ≤ y) :
    A.eval (fun x => g (y + x)) = 0 := by
  rw [Atoms.eval]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hwi : A.w i = 0
  · rw [hwi, zero_mul]
  · have hu := (hA i).2 hwi
    rw [hz (y + A.u i) (by linarith [hu.1]), mul_zero]

/-- A tuple of length `n` has support of size at most `n`, so a subset
larger than `n` carries no term at all. -/
theorem multiTerm_eq_zero_of_card_lt (S : Finset B.Place) {n : ℕ} (h : n < S.card) :
    multiTerm B S n = 0 := by
  rw [multiTerm]
  refine Finset.sum_eq_zero fun k hk => ?_
  exfalso
  obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
  have hsum : ∑ j ∈ S, k j = n := (Finset.mem_piAntidiag.mp hk1).1
  have hge : S.card ≤ ∑ j ∈ S, k j := by
    calc S.card = ∑ _j ∈ S, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ j ∈ S, k j := Finset.sum_le_sum fun j hj => Nat.one_le_iff_ne_zero.mpr (hk2 j hj)
  omega

/-- The multinomial weight of a composition, cut down by the factorials
that `nestedInt_factorial` leaves behind, is `n!` times the reciprocal
product.  This is where the numbers of `compSum` enter. -/
theorem multinomial_factorial_sum (s n : ℕ) :
    ∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0),
        (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
          ∏ r, (((c r - 1).factorial : ℕ) : ℝ)
      = (n.factorial : ℝ) * compSum s n := by
  rw [compSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨hc1, hc2⟩ := Finset.mem_filter.mp hc
  have hsum : ∑ r : Fin s, c r = n := (Finset.mem_piAntidiag.mp hc1).1
  have hspec := Nat.multinomial_spec (univ : Finset (Fin s)) c
  rw [hsum] at hspec
  have hcast : (∏ r : Fin s, ((c r).factorial : ℝ)) *
      (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) = (n.factorial : ℝ) := by
    have := congrArg (fun m : ℕ => (m : ℝ)) hspec
    push_cast at this
    exact this
  have hprod : ∏ r : Fin s, (((c r - 1).factorial : ℕ) : ℝ)
      = (∏ r : Fin s, ((c r).factorial : ℝ)) * ∏ r : Fin s, (1 / (c r : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    have hcr : c r ≠ 0 := hc2 r
    have hne : ((c r : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr hcr
    have hfac : ((c r).factorial : ℝ) = (c r : ℝ) * (((c r - 1).factorial : ℕ) : ℝ) := by
      have : (c r).factorial = (c r) * (c r - 1).factorial := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hcr
        rw [hm, Nat.factorial_succ, Nat.succ_sub_one]
      exact_mod_cast congrArg (fun m : ℕ => (m : ℝ)) this
    rw [hfac]
    field_simp
  rw [hprod, ← mul_assoc]
  rw [show (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
      ∏ r : Fin s, ((c r).factorial : ℝ)
    = (∏ r : Fin s, ((c r).factorial : ℝ)) *
      (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) from by ring, hcast]

/-- A composition read as a tuple sum: the nested prime sum of a
composition is the sum over all tuples of that length. -/
theorem tuple_term_sum (C : Box) (F : ℝ → ℝ) {s : ℕ}
    (c : Fin s → ℕ) (hc : ∀ r, c r ≠ 0) :
    ∑ t : Fin s → C.Place,
        (∏ r, coordLog C.J (t r).val ^ c r / (C.p (t r) - 1)) *
          F (∑ r, coordLog C.J (t r).val)
      = nestedPrime C (List.ofFn (fun r => c r - 1)) F 0 := by
  rw [nestedPrime_tuple C F s (fun r => c r - 1) 0]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hpow : ∀ r : Fin s, c r - 1 + 1 = c r :=
    fun r => Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (hc r))
  simp only [hpow, zero_add]

/-- One size of the expansion, from subsets to the nested prime sum.  The
`s!` counts the orderings of a subset, `multiTerm_reindex` turns the
multinomial expansion on a subset into one on a tuple, and
`tuple_term_sum` recognizes the result as a nested prime sum -- at the
cost of the tuples that are not injective, which are subtracted off. -/
theorem group_to_nested (C : Box) (F : ℝ → ℝ) (s n : ℕ) :
    (s.factorial : ℝ) * ∑ S ∈ Finset.powersetCard s (univ : Finset C.Place),
        ((∏ j ∈ S, 1/(C.p j - 1)) * multiTerm C S n *
          F (∑ j ∈ S, coordLog C.J j.val))
      = (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0),
            (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
              nestedPrime C (List.ofFn (fun r => c r - 1)) F 0)
        - ∑ t ∈ (univ : Finset (Fin s → C.Place)).filter (fun t => ¬ Function.Injective t),
            (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter
                (fun c => ∀ r, c r ≠ 0),
              (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
                ((∏ r, coordLog C.J (t r).val ^ c r / (C.p (t r) - 1)) *
                  F (∑ r, coordLog C.J (t r).val))) := by
  have hinj : ∀ t ∈ (univ : Finset (Fin s → C.Place)).filter (fun t => Function.Injective t),
      ((∏ j ∈ Finset.image t univ, 1/(C.p j - 1)) * multiTerm C (Finset.image t univ) n *
        F (∑ j ∈ Finset.image t univ, coordLog C.J j.val))
      = ∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0),
          (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
            ((∏ r, coordLog C.J (t r).val ^ c r / (C.p (t r) - 1)) *
              F (∑ r, coordLog C.J (t r).val)) := by
    intro t ht
    have hti : Function.Injective t := (Finset.mem_filter.mp ht).2
    rw [multiTerm_reindex C hti,
      Finset.prod_image (fun x _ y _ h => hti h),
      Finset.sum_image (fun x _ y _ h => hti h),
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hsplit : ∏ r, (coordLog C.J (t r).val ^ c r / (C.p (t r) - 1))
        = (∏ r, coordLog C.J (t r).val ^ c r) * ∏ r, (1/(C.p (t r) - 1)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ => by rw [div_eq_mul_one_div]
    rw [hsplit]
    ring
  have hall : ∑ t : Fin s → C.Place,
      (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0),
        (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
          ((∏ r, coordLog C.J (t r).val ^ c r / (C.p (t r) - 1)) *
            F (∑ r, coordLog C.J (t r).val)))
      = ∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0),
          (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
            nestedPrime C (List.ofFn (fun r => c r - 1)) F 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [← Finset.mul_sum,
      tuple_term_sum C F c (fun r => (Finset.mem_filter.mp hc).2 r)]
  have hsplit2 := Finset.sum_filter_add_sum_filter_not
    (univ : Finset (Fin s → C.Place)) (fun t => Function.Injective t)
    (fun t => ∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter
        (fun c => ∀ r, c r ≠ 0),
      (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
        ((∏ r, coordLog C.J (t r).val ^ c r / (C.p (t r) - 1)) *
          F (∑ r, coordLog C.J (t r).val)))
  rw [hall] at hsplit2
  rw [Finset.mul_sum, ← sum_injective_image C
    (fun S => (∏ j ∈ S, 1/(C.p j - 1)) * multiTerm C S n *
      F (∑ j ∈ S, coordLog C.J j.val)),
    Finset.sum_congr rfl hinj]
  linarith [hsplit2]

set_option maxHeartbeats 800000 in
include E hd hm hw hq in
/-- The tuples that repeat a place are negligible.  Two coordinates
sharing a place put two factors `1/(p-1)` on the same prime, and
`share_pow_tendsto` sends that sum to zero while the other coordinates
contribute a bounded mass. -/
theorem non_injective_tendsto (ha : 0 < a) {G : ℝ} (hG : 0 ≤ G) {s : ℕ}
    (c : Fin (s+2) → ℕ) (hc : ∀ r, c r ≠ 0) (Fk : ℕ → ℝ → ℝ)
    (hFk : ∀ k y, |Fk k y| ≤ G) :
    Tendsto (fun k => ∑ t ∈ (univ : Finset (Fin (s+2) → (boxAt (J k) P a).Place)).filter
        (fun t => ¬ Function.Injective t),
        (∏ r, coordLog (J k) (t r).val ^ c r / ((boxAt (J k) P a).p (t r) - 1)) *
          Fk k (∑ r, coordLog (J k) (t r).val)) atTop (𝓝 0) := by
  have hone : ∀ r, 1 ≤ c r := fun r => Nat.one_le_iff_ne_zero.mpr (hc r)
  set W : ℝ := ∑ q : Fin (s+2), a^(c q - 1) * (a+1) with hWdef
  have hWnn : 0 ≤ W := Finset.sum_nonneg fun q _ => by positivity
  set D : ℕ → ℝ := fun k => ∑ q : Fin (s+2), ∑ q' : Fin (s+2),
    ∑ j : (boxAt (J k) P a).Place,
      coordLog (J k) j.val ^ (c q + c q') / ((boxAt (J k) P a).p j - 1) *
        (1/((boxAt (J k) P a).p j - 1)) with hDdef
  have hinner : ∀ q q' : Fin (s+2), ∀ (k : ℕ), ∀ j : (boxAt (J k) P a).Place,
      (0:ℝ) ≤ coordLog (J k) j.val ^ (c q + c q') / ((boxAt (J k) P a).p j - 1) *
        (1/((boxAt (J k) P a).p j - 1)) := by
    intro q q' k j
    have h1 : (0:ℝ) < (boxAt (J k) P a).p j - 1 := place_sub_pos _ j
    have h2 : (0:ℝ) ≤ coordLog (J k) j.val := coordLog_place_nonneg _ j
    positivity
  have hD0 : Tendsto D atTop (𝓝 0) := by
    have hterm : ∀ q q' : Fin (s+2), Tendsto (fun k => ∑ j : (boxAt (J k) P a).Place,
        coordLog (J k) j.val ^ (c q + c q') / ((boxAt (J k) P a).p j - 1) *
          (1/((boxAt (J k) P a).p j - 1))) atTop (𝓝 0) :=
      fun q q' => share_pow_tendsto J P E hd hm hw hq ha
        (le_trans (hone q) (Nat.le_add_right _ _))
    have hsum := tendsto_finset_sum (univ : Finset (Fin (s+2)))
      (fun q _ => tendsto_finset_sum (univ : Finset (Fin (s+2)))
        (fun q' _ => hterm q q'))
    rw [Finset.sum_const_zero, Finset.sum_const_zero] at hsum
    rw [hDdef]
    exact hsum
  have hbound : Tendsto (fun k => (G * ((((s+2) * (s+2) : ℕ)) : ℝ)) * (D k * W ^ s))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => D k * W ^ s) atTop (𝓝 (0 * W ^ s)) := hD0.mul_const _
    rw [zero_mul] at h1
    have h2 := h1.const_mul (G * ((((s+2) * (s+2) : ℕ)) : ℝ))
    rw [mul_zero] at h2
    exact h2
  refine squeeze_zero_norm' ?_ hbound
  have hlev : ∀ᶠ k in atTop, ∀ q : Fin (s+2),
      (∑ j : (boxAt (J k) P a).Place,
        coordLog (J k) j.val ^ c q / ((boxAt (J k) P a).p j - 1)) ≤ W := by
    rw [Filter.eventually_all]
    intro q
    filter_upwards [prime_weight_bound J P E hd hm hw hq ha (c q - 1)] with k hk
    rw [Nat.sub_add_cancel (hone q)] at hk
    refine hk.trans ?_
    refine Finset.single_le_sum (f := fun q : Fin (s+2) => a^(c q - 1) * (a+1))
      (fun q' _ => by positivity) (Finset.mem_univ q)
  filter_upwards [hlev] with k hk
  have hwnn : ∀ (q : Fin (s+2)) (j : (boxAt (J k) P a).Place),
      (0:ℝ) ≤ coordLog (J k) j.val ^ c q / ((boxAt (J k) P a).p j - 1) :=
    fun q j => div_nonneg (pow_nonneg (coordLog_place_nonneg _ j) _)
      (place_sub_pos _ j).le
  have hDle : ∀ q q' : Fin (s+2),
      (∑ j : (boxAt (J k) P a).Place,
        coordLog (J k) j.val ^ c q' / ((boxAt (J k) P a).p j - 1) *
          (coordLog (J k) j.val ^ c q / ((boxAt (J k) P a).p j - 1))) ≤ D k := by
    intro q q'
    have hre : (∑ j : (boxAt (J k) P a).Place,
        coordLog (J k) j.val ^ c q' / ((boxAt (J k) P a).p j - 1) *
          (coordLog (J k) j.val ^ c q / ((boxAt (J k) P a).p j - 1)))
        = ∑ j : (boxAt (J k) P a).Place,
          coordLog (J k) j.val ^ (c q + c q') / ((boxAt (J k) P a).p j - 1) *
            (1/((boxAt (J k) P a).p j - 1)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add]
      field_simp
      ring
    rw [hre, hDdef]
    refine le_trans (Finset.single_le_sum
      (f := fun q'' : Fin (s+2) => ∑ j : (boxAt (J k) P a).Place,
        coordLog (J k) j.val ^ (c q + c q'') / ((boxAt (J k) P a).p j - 1) *
          (1/((boxAt (J k) P a).p j - 1)))
      (fun q'' _ => Finset.sum_nonneg fun j _ => hinner q q'' k j) (Finset.mem_univ q')) ?_
    exact Finset.single_le_sum
      (f := fun q'' : Fin (s+2) => ∑ q' : Fin (s+2), ∑ j : (boxAt (J k) P a).Place,
        coordLog (J k) j.val ^ (c q'' + c q') / ((boxAt (J k) P a).p j - 1) *
          (1/((boxAt (J k) P a).p j - 1)))
      (fun q'' _ => Finset.sum_nonneg fun q' _ =>
        Finset.sum_nonneg fun j _ => hinner q'' q' k j) (Finset.mem_univ q)
  have hmain := non_injective_bound
    (w := fun (q : Fin (s+2)) (j : (boxAt (J k) P a).Place) =>
      coordLog (J k) j.val ^ c q / ((boxAt (J k) P a).p j - 1))
    hwnn hk hDle
  have hmain2 : (∑ t ∈ (univ : Finset (Fin (s+2) → (boxAt (J k) P a).Place)).filter
      (fun t => ¬ Function.Injective t),
      ∏ r, coordLog (J k) (t r).val ^ c r / ((boxAt (J k) P a).p (t r) - 1))
      ≤ ((((s+2) * (s+2) : ℕ)) : ℝ) * (D k * W ^ s) := by
    first
      | exact hmain
      | (simp only [Finset.filter_congr_decidable] at hmain; exact hmain)
      | (convert hmain using 2 <;> exact Subsingleton.elim _ _)
      | (convert hmain using 3 <;> exact Subsingleton.elim _ _)
  rw [Real.norm_eq_abs]
  calc |∑ t ∈ (univ : Finset (Fin (s+2) → (boxAt (J k) P a).Place)).filter
        (fun t => ¬ Function.Injective t),
        (∏ r, coordLog (J k) (t r).val ^ c r / ((boxAt (J k) P a).p (t r) - 1)) *
          Fk k (∑ r, coordLog (J k) (t r).val)|
      ≤ ∑ t ∈ (univ : Finset (Fin (s+2) → (boxAt (J k) P a).Place)).filter
          (fun t => ¬ Function.Injective t),
          |(∏ r, coordLog (J k) (t r).val ^ c r / ((boxAt (J k) P a).p (t r) - 1)) *
            Fk k (∑ r, coordLog (J k) (t r).val)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ (univ : Finset (Fin (s+2) → (boxAt (J k) P a).Place)).filter
          (fun t => ¬ Function.Injective t),
          (∏ r, coordLog (J k) (t r).val ^ c r / ((boxAt (J k) P a).p (t r) - 1)) * G := by
        refine sum_le_sum fun t _ => ?_
        rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun r _ => hwnn r (t r))]
        exact mul_le_mul_of_nonneg_left (hFk k _)
          (Finset.prod_nonneg fun r _ => hwnn r (t r))
    _ = (∑ t ∈ (univ : Finset (Fin (s+2) → (boxAt (J k) P a).Place)).filter
          (fun t => ¬ Function.Injective t),
          ∏ r, coordLog (J k) (t r).val ^ c r / ((boxAt (J k) P a).p (t r) - 1)) * G := by
        rw [Finset.sum_mul]
    _ ≤ ((((s+2) * (s+2) : ℕ)) : ℝ) * (D k * W ^ s) * G :=
        mul_le_mul_of_nonneg_right hmain2 hG
    _ = (G * ((((s+2) * (s+2) : ℕ)) : ℝ)) * (D k * W ^ s) := by ring

include E hd hm hw hq in
/-- The whole non-injective remainder of one size vanishes in the limit.
For sizes zero and one there is nothing to discard, every tuple being
injective; from size two on this is `non_injective_tendsto` applied to
each composition, finitely many and not depending on k. -/
theorem non_injective_group_tendsto (ha : 0 < a) {G : ℝ} (hG : 0 ≤ G) (s n : ℕ)
    (Fk : ℕ → ℝ → ℝ) (hFk : ∀ k y, |Fk k y| ≤ G) :
    Tendsto (fun k => ∑ t ∈ (univ : Finset (Fin s → (boxAt (J k) P a).Place)).filter
        (fun t => ¬ Function.Injective t),
        (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0),
          (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
            ((∏ r, coordLog (J k) (t r).val ^ c r / ((boxAt (J k) P a).p (t r) - 1)) *
              Fk k (∑ r, coordLog (J k) (t r).val)))) atTop (𝓝 0) := by
  rcases s with _ | s'
  · have hall : ∀ k : ℕ, (univ : Finset (Fin 0 → (boxAt (J k) P a).Place)).filter
        (fun t => ¬ Function.Injective t) = ∅ := by
      intro k
      refine Finset.filter_eq_empty_iff.mpr fun t _ => ?_
      exact not_not.mpr fun x y _ => Subsingleton.elim x y
    simp only [hall, Finset.sum_empty]
    exact tendsto_const_nhds
  · rcases s' with _ | m
    · have hall : ∀ k : ℕ, (univ : Finset (Fin 1 → (boxAt (J k) P a).Place)).filter
          (fun t => ¬ Function.Injective t) = ∅ := by
        intro k
        refine Finset.filter_eq_empty_iff.mpr fun t _ => ?_
        exact not_not.mpr fun x y _ => Subsingleton.elim x y
      simp only [hall, Finset.sum_empty]
      exact tendsto_const_nhds
    · have hlim : ∀ c ∈ (Finset.piAntidiag (univ : Finset (Fin (m+2))) n).filter
          (fun c => ∀ r, c r ≠ 0),
          Tendsto (fun k => (Nat.multinomial (univ : Finset (Fin (m+2))) c : ℝ) *
            ∑ t ∈ (univ : Finset (Fin (m+2) → (boxAt (J k) P a).Place)).filter
              (fun t => ¬ Function.Injective t),
              ((∏ r, coordLog (J k) (t r).val ^ c r / ((boxAt (J k) P a).p (t r) - 1)) *
                Fk k (∑ r, coordLog (J k) (t r).val))) atTop (𝓝 0) := by
        intro c hc
        have h0 := non_injective_tendsto J P E hd hm hw hq ha hG c
          (fun r => (Finset.mem_filter.mp hc).2 r) Fk hFk
        have h1 := h0.const_mul ((Nat.multinomial (univ : Finset (Fin (m+2))) c : ℝ))
        rw [mul_zero] at h1
        exact h1
      have hsum := tendsto_finset_sum _ hlim
      rw [Finset.sum_const_zero] at hsum
      refine hsum.congr fun k => ?_
      rw [Finset.sum_congr rfl (fun c (_ : c ∈ (Finset.piAntidiag (univ : Finset (Fin (m+2))) n).filter
          (fun c => ∀ r, c r ≠ 0)) => Finset.mul_sum _ _ _), Finset.sum_comm]

theorem jay_bound {a : ℝ} {g : ℝ → ℝ} (hg : Rank.Test a g) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ y, 0 ≤ y → |Rank.J a g y| ≤ G := by
  obtain ⟨G, hG⟩ := (isCompact_Icc (a := (0:ℝ)) (b := a)).exists_bound_of_continuousOn
    (Rank.j_smooth hg.1 a).continuous.continuousOn
  refine ⟨max G 0, le_max_right _ _, fun y hy => ?_⟩
  by_cases hya : y ≤ a
  · exact le_trans (hG y ⟨hy, hya⟩) (le_max_left _ _)
  · rw [jay_vanishPast hg y (le_of_not_le hya), abs_zero]
    exact le_max_right _ _

/-- The correction bound of `corr_set_le`, with the test bounded only on
the half line -- which is all a test of `Rank.Test` type gives. -/
theorem corr_set_le_half {g : ℝ → ℝ} {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ x, 0 ≤ x → |g x| ≤ G) {u : ℝ} (hu : 0 ≤ u) (S : Finset B.Place) :
    |corrSet B g u S| ≤ G * (∑ j ∈ S, 1/(B.p j - 1)) * totalMass B := by
  have hBc : (0:ℝ) ≤ B.c * T B.J := Bc_nonneg B
  have hinv : (0:ℝ) ≤ (B.c * T B.J)⁻¹ := inv_nonneg.mpr hBc
  have key : |corrSet B g u S| ≤ G * ((∑ c : Divisor B.Place, if ∀ j ∈ S, ¬ c j then 0 else
      Squarefree.weight B.p c * Squarefree.cut B.p B.X c) * (B.c * T B.J)⁻¹) := by
    rw [corrSet, Finset.sum_mul, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
    by_cases hc : ∀ j ∈ S, ¬ c j
    · rw [if_pos hc, if_pos hc]
      simp
    · rw [if_neg hc, if_neg hc, abs_mul,
        abs_of_nonneg (div_nonneg (mul_nonneg (weight_nonneg B c) (cut_nonneg B c)) hBc),
        div_eq_mul_inv, mul_comm G]
      exact mul_le_mul_of_nonneg_left (hG _ (by linarith [log_index_nonneg B c]))
        (mul_nonneg (mul_nonneg (weight_nonneg B c) (cut_nonneg B c)) hinv)
  refine key.trans ?_
  rw [totalMass_inv]
  calc G * ((∑ c : Divisor B.Place, if ∀ j ∈ S, ¬ c j then 0 else
          Squarefree.weight B.p c * Squarefree.cut B.p B.X c) * (B.c * T B.J)⁻¹)
      ≤ G * (((∑ j ∈ S, 1/(B.p j - 1)) *
          ∑ c : Divisor B.Place, Squarefree.weight B.p c * Squarefree.cut B.p B.X c) *
          (B.c * T B.J)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mass_meets_set B S) hinv) hG0
    _ = G * (∑ j ∈ S, 1/(B.p j - 1)) *
          ((∑ c : Divisor B.Place, Squarefree.weight B.p c * Squarefree.cut B.p B.X c) *
            (B.c * T B.J)⁻¹) := by ring

theorem multiTerm_nonneg (C : Box) (S : Finset C.Place) (n : ℕ) :
    0 ≤ multiTerm C S n := by
  rw [multiTerm]
  refine Finset.sum_nonneg fun k _ => ?_
  refine mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun j _ => ?_)
  exact pow_nonneg (coordLog_place_nonneg C j) _

/-- A product of per-coordinate weights with one extra factor at a
distinguished coordinate, summed over all tuples: the distinguished
coordinate carries the extra factor and the others contribute their mass.
This is the shape the correction takes once the subsets are read as
tuples. -/
theorem pinned_defect_bound {α : Type} [Fintype α] {s : ℕ} (w : Fin s → α → ℝ)
    (v : α → ℝ) (hw : ∀ q x, 0 ≤ w q x) (hv : ∀ x, 0 ≤ v x)
    {W Dq : ℝ} (hW : ∀ q, ∑ x : α, w q x ≤ W) (hW0 : 0 ≤ W) (q₀ : Fin s)
    (hD : ∑ x : α, w q₀ x * v x ≤ Dq) (hD0 : 0 ≤ Dq) :
    ∑ t : Fin s → α, (∏ q, w q (t q)) * v (t q₀) ≤ Dq * W ^ (s - 1) := by
  classical
  set v' : Fin s → α → ℝ := fun q x => if q = q₀ then w q x * v x else w q x with hv'def
  have hvnn : ∀ q x, 0 ≤ v' q x := by
    intro q x
    rw [hv'def]
    by_cases hq : q = q₀
    · simp only [if_pos hq]
      exact mul_nonneg (hw q x) (hv x)
    · simp only [if_neg hq]
      exact hw q x
  have hterm : ∀ t : Fin s → α, (∏ q, w q (t q)) * v (t q₀) = ∏ q, v' q (t q) := by
    intro t
    rw [← Finset.mul_prod_erase (univ : Finset (Fin s)) (fun q => v' q (t q))
        (Finset.mem_univ q₀),
      ← Finset.mul_prod_erase (univ : Finset (Fin s)) (fun q => w q (t q))
        (Finset.mem_univ q₀)]
    have h1 : v' q₀ (t q₀) = w q₀ (t q₀) * v (t q₀) := by
      simp [hv'def]
    have h2 : ∏ q ∈ (univ : Finset (Fin s)).erase q₀, v' q (t q)
        = ∏ q ∈ (univ : Finset (Fin s)).erase q₀, w q (t q) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      simp [hv'def, Finset.ne_of_mem_erase hq]
    rw [h1, h2]
    ring
  rw [Finset.sum_congr rfl (fun t (_ : t ∈ (univ : Finset (Fin s → α))) => hterm t),
    tuple_prod_sum v']
  have hq0 : ∑ x : α, v' q₀ x ≤ Dq := by
    refine le_trans (le_of_eq ?_) hD
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [hv'def]
  have hrest : ∀ q ∈ (univ : Finset (Fin s)).erase q₀, ∑ x : α, v' q x ≤ W := by
    intro q hq
    refine le_trans (le_of_eq ?_) (hW q)
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [hv'def, Finset.ne_of_mem_erase hq]
  rw [← Finset.mul_prod_erase (univ : Finset (Fin s)) (fun q => ∑ x : α, v' q x)
    (Finset.mem_univ q₀)]
  have hprod : ∏ q ∈ (univ : Finset (Fin s)).erase q₀, (∑ x : α, v' q x) ≤ W ^ (s - 1) := by
    refine le_trans (Finset.prod_le_prod (fun q _ => Finset.sum_nonneg fun x _ => hvnn q x)
      hrest) (le_of_eq ?_)
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ q₀),
      Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul hq0 hprod (Finset.prod_nonneg fun q _ =>
    Finset.sum_nonneg fun x _ => hvnn q x) hD0

/-- One size of the correction, read as a sum over tuples.  On the
injective tuples this is an identity -- the subsets of size s are their
images, counted s! times -- and the tuples that repeat a place only add
nonnegative terms. -/
theorem corr_group_to_tuples (C : Box) {K : ℝ} (hK : 0 ≤ K) (s n : ℕ) :
    (s.factorial : ℝ) * ∑ S ∈ Finset.powersetCard s (univ : Finset C.Place),
        ((∏ j ∈ S, 1/(C.p j - 1)) * multiTerm C S n * (K * (∑ j ∈ S, 1/(C.p j - 1))))
      ≤ ∑ t : Fin s → C.Place,
          (K * ∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter
              (fun c => ∀ r, c r ≠ 0),
            (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) * ∑ r₀ : Fin s,
              ((∏ r, coordLog C.J (t r).val ^ c r / (C.p (t r) - 1)) *
                (1/(C.p (t r₀) - 1)))) := by
  classical
  have hinvnn : ∀ j : C.Place, (0:ℝ) ≤ 1/(C.p j - 1) :=
    fun j => one_div_nonneg.mpr (place_sub_pos C j).le
  have hwnn : ∀ (m : ℕ) (j : C.Place),
      (0:ℝ) ≤ coordLog C.J j.val ^ m / (C.p j - 1) :=
    fun m j => div_nonneg (pow_nonneg (coordLog_place_nonneg C j) _)
      (place_sub_pos C j).le
  have hPsinn : ∀ t : Fin s → C.Place, (0:ℝ) ≤
      (K * ∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter
          (fun c => ∀ r, c r ≠ 0),
        (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) * ∑ r₀ : Fin s,
          ((∏ r, coordLog C.J (t r).val ^ c r / (C.p (t r) - 1)) *
            (1/(C.p (t r₀) - 1)))) := by
    intro t
    refine mul_nonneg hK (Finset.sum_nonneg fun c _ => ?_)
    refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun r₀ _ => ?_)
    exact mul_nonneg (Finset.prod_nonneg fun r _ => hwnn _ (t r)) (hinvnn _)
  have hinj : ∀ t ∈ (univ : Finset (Fin s → C.Place)).filter
      (fun t => Function.Injective t),
      ((∏ j ∈ Finset.image t univ, 1/(C.p j - 1)) * multiTerm C (Finset.image t univ) n *
        (K * (∑ j ∈ Finset.image t univ, 1/(C.p j - 1))))
      = (K * ∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter
            (fun c => ∀ r, c r ≠ 0),
          (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) * ∑ r₀ : Fin s,
            ((∏ r, coordLog C.J (t r).val ^ c r / (C.p (t r) - 1)) *
              (1/(C.p (t r₀) - 1)))) := by
    intro t ht
    have hti : Function.Injective t := (Finset.mem_filter.mp ht).2
    rw [multiTerm_reindex C hti,
      Finset.prod_image (fun x _ y _ h => hti h),
      Finset.sum_image (fun x _ y _ h => hti h)]
    have hQ : ∀ c : Fin s → ℕ, ∑ r₀ : Fin s,
        ((∏ r, coordLog C.J (t r).val ^ c r / (C.p (t r) - 1)) * (1/(C.p (t r₀) - 1)))
        = ((∏ r, coordLog C.J (t r).val ^ c r) * ∏ r, (1:ℝ)/(C.p (t r) - 1)) *
          (∑ r₀ : Fin s, 1/(C.p (t r₀) - 1)) := by
      intro c
      rw [← Finset.mul_sum]
      congr 1
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ => by rw [div_eq_mul_one_div]
    have hR : ∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter
          (fun c => ∀ r, c r ≠ 0),
          (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
            (((∏ r, coordLog C.J (t r).val ^ c r) * ∏ r, (1:ℝ)/(C.p (t r) - 1)) *
              (∑ r₀ : Fin s, 1/(C.p (t r₀) - 1)))
        = (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter
              (fun c => ∀ r, c r ≠ 0),
            (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
              ∏ r, coordLog C.J (t r).val ^ c r) *
          ((∏ r, (1:ℝ)/(C.p (t r) - 1)) * (∑ r₀ : Fin s, 1/(C.p (t r₀) - 1))) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by ring
    simp only [hQ]
    rw [hR]
    ring
  rw [Finset.mul_sum, ← sum_injective_image C
    (fun S => (∏ j ∈ S, 1/(C.p j - 1)) * multiTerm C S n *
      (K * (∑ j ∈ S, 1/(C.p j - 1)))), Finset.sum_congr rfl hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun t _ _ => hPsinn t)

/-- Moving a sum over tuples past a weighted sum over compositions. -/
theorem sum_swap_three {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq γ]
    (comps : Finset γ) (K : ℝ) (m : γ → ℝ) (g : γ → β → α → ℝ) :
    ∑ t : α, (K * ∑ c ∈ comps, m c * ∑ r : β, g c r t)
      = K * ∑ c ∈ comps, m c * ∑ r : β, ∑ t : α, g c r t := by
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]

include E hp hd hm hw hq in
/-- One size of the correction vanishes in the limit.  The correction at a
subset `S` is at most a `1/(p-1)` share of the mass for the places of `S`,
so after the subsets are read as tuples one coordinate carries an extra
factor `1/(p-1)`; `pinned_defect_bound` factors the tuple sum and
`share_pow_tendsto` sends that coordinate to zero. -/
theorem corr_group_tendsto (ha : 0 < a) {g : ℝ → ℝ} (hg : Rank.Test a g) (n s : ℕ) :
    Tendsto (fun k => (s.factorial : ℝ) *
        ∑ S ∈ Finset.powersetCard s (univ : Finset (boxAt (J k) P a).Place),
          ((∏ j ∈ S, 1/((boxAt (J k) P a).p j - 1)) * multiTerm (boxAt (J k) P a) S n *
            corrSet (boxAt (J k) P a) g (∑ j ∈ S, coordLog (J k) j.val) S))
      atTop (𝓝 0) := by
  classical
  obtain ⟨G, hG0, hG⟩ := test_bound hg
  set K : ℝ := G * (a + 1) with hKdef
  have hK0 : 0 ≤ K := mul_nonneg hG0 (by linarith)
  set comps := (Finset.piAntidiag (univ : Finset (Fin s)) n).filter
    (fun c => ∀ r, c r ≠ 0) with hcompsdef
  have hmemc : ∀ c ∈ comps, ∀ r : Fin s, c r ≠ 0 := by
    intro c hc r
    rw [hcompsdef] at hc
    exact (Finset.mem_filter.mp hc).2 r
  set Bd : ℕ → ℝ := fun k => K * ∑ c ∈ comps,
      (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
        ∑ r₀ : Fin s, ((∑ j : (boxAt (J k) P a).Place,
            coordLog (J k) j.val ^ c r₀ / ((boxAt (J k) P a).p j - 1) *
              (1/((boxAt (J k) P a).p j - 1))) *
          (∑ r : Fin s, a ^ (c r - 1) * (a + 1)) ^ (s - 1)) with hBddef
  have hBd : Tendsto Bd atTop (𝓝 0) := by
    have h1 : ∀ c ∈ comps, Tendsto (fun k =>
        (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
          ∑ r₀ : Fin s, ((∑ j : (boxAt (J k) P a).Place,
              coordLog (J k) j.val ^ c r₀ / ((boxAt (J k) P a).p j - 1) *
                (1/((boxAt (J k) P a).p j - 1))) *
            (∑ r : Fin s, a ^ (c r - 1) * (a + 1)) ^ (s - 1))) atTop (𝓝 0) := by
      intro c hc
      have h2 : ∀ r₀ : Fin s, Tendsto (fun k => (∑ j : (boxAt (J k) P a).Place,
          coordLog (J k) j.val ^ c r₀ / ((boxAt (J k) P a).p j - 1) *
            (1/((boxAt (J k) P a).p j - 1))) *
          (∑ r : Fin s, a ^ (c r - 1) * (a + 1)) ^ (s - 1)) atTop (𝓝 0) := by
        intro r₀
        have hone : 1 ≤ c r₀ := Nat.one_le_iff_ne_zero.mpr (hmemc c hc r₀)
        have := (share_pow_tendsto J P E hd hm hw hq ha hone).mul_const
          ((∑ r : Fin s, a ^ (c r - 1) * (a + 1)) ^ (s - 1))
        rw [zero_mul] at this
        exact this
      have h3 := tendsto_finset_sum (univ : Finset (Fin s)) (fun r₀ _ => h2 r₀)
      rw [Finset.sum_const_zero] at h3
      have h4 := h3.const_mul ((Nat.multinomial (univ : Finset (Fin s)) c : ℝ))
      rw [mul_zero] at h4
      exact h4
    have h5 := tendsto_finset_sum comps h1
    rw [Finset.sum_const_zero] at h5
    have h6 := h5.const_mul K
    rw [mul_zero] at h6
    exact h6
  have hlevels : ∀ᶠ k in atTop, ∀ c ∈ comps, ∀ q : Fin s,
      (∑ j : (boxAt (J k) P a).Place,
        coordLog (J k) j.val ^ c q / ((boxAt (J k) P a).p j - 1))
        ≤ ∑ r : Fin s, a ^ (c r - 1) * (a + 1) := by
    refine Filter.eventually_all_finset comps |>.mpr fun c hc => ?_
    refine Filter.eventually_all.mpr fun q => ?_
    filter_upwards [prime_weight_bound J P E hd hm hw hq ha (c q - 1)] with k hk
    have hone : 1 ≤ c q := Nat.one_le_iff_ne_zero.mpr (hmemc c hc q)
    rw [Nat.sub_add_cancel hone] at hk
    refine hk.trans (Finset.single_le_sum (f := fun r : Fin s => a ^ (c r - 1) * (a + 1))
      (fun r _ => mul_nonneg (pow_nonneg ha.le _) (by linarith)) (Finset.mem_univ q))
  refine squeeze_zero_norm' ?_ hBd
  filter_upwards [(common_regular J P a E hp hd hm hw hq).mass ha, hlevels] with k hmass hlev
  rw [Real.norm_eq_abs]
  have hmt : totalMass (boxAt (J k) P a) ≤ a + 1 := by
    rw [totalMass_eq]; exact hmass
  have hfac0 : (0:ℝ) ≤ (s.factorial : ℝ) := Nat.cast_nonneg _
  have hstep1 : |(s.factorial : ℝ) *
      ∑ S ∈ Finset.powersetCard s (univ : Finset (boxAt (J k) P a).Place),
        ((∏ j ∈ S, 1/((boxAt (J k) P a).p j - 1)) * multiTerm (boxAt (J k) P a) S n *
          corrSet (boxAt (J k) P a) g (∑ j ∈ S, coordLog (J k) j.val) S)|
      ≤ (s.factorial : ℝ) *
        ∑ S ∈ Finset.powersetCard s (univ : Finset (boxAt (J k) P a).Place),
          ((∏ j ∈ S, 1/((boxAt (J k) P a).p j - 1)) * multiTerm (boxAt (J k) P a) S n *
            (K * (∑ j ∈ S, 1/((boxAt (J k) P a).p j - 1)))) := by
    rw [abs_mul, abs_of_nonneg hfac0]
    refine mul_le_mul_of_nonneg_left ?_ hfac0
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ => ?_)
    have hpnn : (0:ℝ) ≤ ∏ j ∈ S, 1/((boxAt (J k) P a).p j - 1) :=
      Finset.prod_nonneg fun j _ => one_div_nonneg.mpr (place_sub_pos _ j).le
    have hmnn := multiTerm_nonneg (boxAt (J k) P a) S n
    have hsnn : (0:ℝ) ≤ ∑ j ∈ S, 1/((boxAt (J k) P a).p j - 1) :=
      Finset.sum_nonneg fun j _ => one_div_nonneg.mpr (place_sub_pos _ j).le
    have hu : (0:ℝ) ≤ ∑ j ∈ S, coordLog (J k) j.val :=
      Finset.sum_nonneg fun j _ => coordLog_nonneg (J k) P a j
    rw [abs_mul, abs_of_nonneg (mul_nonneg hpnn hmnn)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hpnn hmnn)
    refine (corr_set_le_half (boxAt (J k) P a) hG0 hG hu S).trans ?_
    refine (mul_le_mul_of_nonneg_left hmt (mul_nonneg hG0 hsnn)).trans (le_of_eq ?_)
    rw [hKdef]; ring
  refine hstep1.trans ((corr_group_to_tuples (boxAt (J k) P a) hK0 s n).trans ?_)
  simp only [boxAt_J]
  rw [← hcompsdef, sum_swap_three comps K
    (fun c => (Nat.multinomial (univ : Finset (Fin s)) c : ℝ))
    (fun c (r₀ : Fin s) (t : Fin s → (boxAt (J k) P a).Place) =>
      (∏ r, coordLog (J k) (t r).val ^ c r /
        ((boxAt (J k) P a).p (t r) - 1)) * (1/((boxAt (J k) P a).p (t r₀) - 1))),
    hBddef]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c hc => ?_) hK0
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r₀ _ => ?_) (Nat.cast_nonneg _)
  refine pinned_defect_bound
    (fun r j => coordLog (J k) j.val ^ c r / ((boxAt (J k) P a).p j - 1))
    (fun j => 1/((boxAt (J k) P a).p j - 1))
    (fun r j => div_nonneg (pow_nonneg (coordLog_nonneg (J k) P a j) _)
      (place_sub_pos _ j).le)
    (fun j => one_div_nonneg.mpr (place_sub_pos _ j).le)
    (fun q => hlev c hc q)
    (Finset.sum_nonneg fun r _ => mul_nonneg (pow_nonneg ha.le _) (by linarith))
    r₀ (le_refl _)
    (Finset.sum_nonneg fun j _ => mul_nonneg
      (div_nonneg (pow_nonneg (coordLog_nonneg (J k) P a j) _) (place_sub_pos _ j).le)
      (one_div_nonneg.mpr (place_sub_pos _ j).le))

include E hp hd hm hw hq in
theorem inner_global (ha : 0 < a) {g : ℝ → ℝ} (hg : Rank.Test a g) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ y, 0 ≤ y →
      |(commonAtoms (boxAt (J k) P a)).eval (fun x => g (y + x)) - Rank.J a g y| ≤ ε := by
  have hJv := jay_vanishPast hg
  filter_upwards [inner_uniform J P E hp hd hm hw hq ha hg ε hε] with k hk y hy
  by_cases hya : y ≤ a
  · exact hk y ⟨hy, hya⟩
  · obtain ⟨-, c, hc, hz⟩ := hg
    rw [eval_vanish_of_on ((common_regular J P a E hp hd hm hw hq).1 k) hc hz
        (le_of_not_le hya),
      hJv y (le_of_not_le hya), sub_self, abs_zero]
    exact hε.le

include E hp hd hm hw hq in
/-- The nested prime sum with the moving inner average in place of its
limit.  The difference is linear in the inner function, so the uniform
bound of `inner_global` is carried through the nest by
`nestedPrime_abs_le_nonneg`, and what is left is `nested_prime_limit`
for the fixed test `Rank.J a g`. -/
theorem nested_prime_inner (ha : 0 < a) {g : ℝ → ℝ} (hg : Rank.Test a g) (cs : List ℕ) :
    Tendsto (fun k => nestedPrime (boxAt (J k) P a) cs
        (fun y => (commonAtoms (boxAt (J k) P a)).eval (fun x => g (y + x))) 0) atTop
      (𝓝 (nestedInt a cs (Rank.J a g) 0)) := by
  have hJ : ContDiff ℝ ∞ (Rank.J a g) := Rank.j_smooth hg.1 a
  have hnn : ∀ x ∈ cs.map (fun c => a^c * (a+1)), (0:ℝ) ≤ x := by
    intro x hx
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
    positivity
  set W : ℝ := (cs.map (fun c => a^c * (a+1))).sum with hWdef
  have hWnn : 0 ≤ W := List.sum_nonneg hnn
  have hlev : ∀ᶠ k in atTop, ∀ c ∈ cs.toFinset,
      (∑ j : (boxAt (J k) P a).Place,
        coordLog (J k) j.val ^ (c+1) / ((boxAt (J k) P a).p j - 1)) ≤ W := by
    rw [Filter.eventually_all_finset]
    intro c hc
    filter_upwards [prime_weight_bound J P E hd hm hw hq ha c] with k hk
    exact hk.trans (List.single_le_sum hnn _
      (List.mem_map_of_mem (List.mem_toFinset.mp hc)))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hden : (0:ℝ) < W ^ cs.length + 1 := by positivity
  have hη0 : 0 < (ε/2) / (W ^ cs.length + 1) := by positivity
  filter_upwards [inner_global J P E hp hd hm hw hq ha hg _ hη0,
    nested_prime_limit J P E hd hm hw hq ha cs (Rank.J a g) hJ 0 (ε/4) (by positivity),
    hlev] with k hk hk2 hk3
  rw [Real.dist_eq]
  have hsplit : nestedPrime (boxAt (J k) P a) cs
        (fun y => (commonAtoms (boxAt (J k) P a)).eval (fun x => g (y + x))) 0
      - nestedInt a cs (Rank.J a g) 0
      = nestedPrime (boxAt (J k) P a) cs
          (fun y => (commonAtoms (boxAt (J k) P a)).eval (fun x => g (y + x))
            - Rank.J a g y) 0
        + (nestedPrime (boxAt (J k) P a) cs (Rank.J a g) 0
            - nestedInt a cs (Rank.J a g) 0) := by
    rw [nestedPrime_sub]
    ring
  rw [hsplit]
  refine lt_of_le_of_lt (abs_add _ _) ?_
  have h1 : |nestedPrime (boxAt (J k) P a) cs
      (fun y => (commonAtoms (boxAt (J k) P a)).eval (fun x => g (y + x))
        - Rank.J a g y) 0|
      ≤ W ^ cs.length * ((ε/2) / (W ^ cs.length + 1)) :=
    nestedPrime_abs_le_nonneg _ (fun y hy => hk y hy) hWnn cs
      (fun c hc => hk3 c (List.mem_toFinset.mpr hc)) 0 le_rfl
  have h2 : |nestedPrime (boxAt (J k) P a) cs (Rank.J a g) 0
      - nestedInt a cs (Rank.J a g) 0| ≤ ε/4 := hk2 0 ⟨le_rfl, le_rfl⟩
  have hWL : (0:ℝ) ≤ W ^ cs.length := pow_nonneg hWnn _
  have h3 : W ^ cs.length * ((ε/2) / (W ^ cs.length + 1)) ≤ ε/2 := by
    rw [mul_div_assoc', div_le_iff₀ hden]
    nlinarith [hε.le]
  linarith

include E hp hd hm hw hq in
/-- The moving inner average is bounded from zero on, uniformly in k once
k is large: it is within one of its limit, which is bounded. -/
theorem inner_bounded (ha : 0 < a) {g : ℝ → ℝ} (hg : Rank.Test a g) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ᶠ k in atTop, ∀ y, 0 ≤ y →
      |(commonAtoms (boxAt (J k) P a)).eval (fun x => g (y + x))| ≤ G := by
  obtain ⟨G, hG0, hG⟩ := jay_bound hg
  refine ⟨G + 1, by linarith, ?_⟩
  filter_upwards [inner_global J P E hp hd hm hw hq ha hg 1 one_pos] with k hk y hy
  have h1 := hk y hy
  have h2 := hG y hy
  have h3 : |(commonAtoms (boxAt (J k) P a)).eval (fun x => g (y + x))|
      ≤ |(commonAtoms (boxAt (J k) P a)).eval (fun x => g (y + x)) - Rank.J a g y|
        + |Rank.J a g y| := by
    simpa using abs_add ((commonAtoms (boxAt (J k) P a)).eval (fun x => g (y + x))
      - Rank.J a g y) (Rank.J a g y)
  linarith

include E hp hd hm hw hq in
/-- The limit of one size of the main term.  `group_to_nested` turns the
subsets of that size into nested prime sums over compositions,
`nested_prime_inner` sends each of those to its integral,
`non_injective_group_tendsto` discards the repeated places, and
`nestedInt_factorial` evaluates every composition as the same n-fold
average -- so only the numbers of `compSum` are left. -/
theorem main_group_tendsto (ha : 0 < a) {g : ℝ → ℝ} (hg : Rank.Test a g) (n s : ℕ) :
    Tendsto (fun k => (s.factorial : ℝ) *
        ∑ S ∈ Finset.powersetCard s (univ : Finset (boxAt (J k) P a).Place),
          ((∏ j ∈ S, 1/((boxAt (J k) P a).p j - 1)) * multiTerm (boxAt (J k) P a) S n *
            (commonAtoms (boxAt (J k) P a)).eval
              (fun x => g ((∑ j ∈ S, coordLog (J k) j.val) + x))))
      atTop (𝓝 ((n.factorial : ℝ) * compSum s n * iterAvg a n (Rank.J a g) 0)) := by
  classical
  have hJ : ContDiff ℝ ∞ (Rank.J a g) := Rank.j_smooth hg.1 a
  have hJV : VanishPast a (Rank.J a g) := jay_vanishPast hg
  obtain ⟨G, hG0, hGk⟩ := inner_bounded J P E hp hd hm hw hq ha hg
  -- the inner average, cut off below zero and switched off where the bound fails
  set Fk : ℕ → ℝ → ℝ := fun k y =>
    if (∀ z, 0 ≤ z → |(commonAtoms (boxAt (J k) P a)).eval (fun x => g (z + x))| ≤ G)
      then (commonAtoms (boxAt (J k) P a)).eval (fun x => g (max y 0 + x)) else 0 with hFkdef
  have hFkb : ∀ k y, |Fk k y| ≤ G := by
    intro k y
    rw [hFkdef]
    by_cases hb : (∀ z, 0 ≤ z →
        |(commonAtoms (boxAt (J k) P a)).eval (fun x => g (z + x))| ≤ G)
    · simp only [if_pos hb]
      exact hb (max y 0) (le_max_right _ _)
    · simp only [if_neg hb, abs_zero]
      exact hG0
  -- the main term of one size, as a nested prime sum minus the repeated places
  have hterm : ∀ k, (s.factorial : ℝ) *
      (∑ S ∈ Finset.powersetCard s (univ : Finset (boxAt (J k) P a).Place),
        ((∏ j ∈ S, 1/((boxAt (J k) P a).p j - 1)) * multiTerm (boxAt (J k) P a) S n *
          (commonAtoms (boxAt (J k) P a)).eval
            (fun x => g ((∑ j ∈ S, coordLog (J k) j.val) + x))))
      = (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0),
            (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
              nestedPrime (boxAt (J k) P a) (List.ofFn (fun r => c r - 1))
                (fun y => (commonAtoms (boxAt (J k) P a)).eval (fun x => g (y + x))) 0)
        - ∑ t ∈ (univ : Finset (Fin s → (boxAt (J k) P a).Place)).filter
            (fun t => ¬ Function.Injective t),
            (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter
                (fun c => ∀ r, c r ≠ 0),
              (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
                ((∏ r, coordLog (J k) (t r).val ^ c r /
                    ((boxAt (J k) P a).p (t r) - 1)) *
                  (commonAtoms (boxAt (J k) P a)).eval
                    (fun x => g ((∑ r, coordLog (J k) (t r).val) + x)))) := by
    intro k
    have h := group_to_nested (boxAt (J k) P a)
      (fun y => (commonAtoms (boxAt (J k) P a)).eval (fun x => g (y + x))) s n
    simpa only [boxAt_J] using h
  rw [tendsto_congr hterm]
  -- the nested prime sums converge to the iterated integrals
  have hmain : Tendsto (fun k =>
      ∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0),
        (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
          nestedPrime (boxAt (J k) P a) (List.ofFn (fun r => c r - 1))
            (fun y => (commonAtoms (boxAt (J k) P a)).eval (fun x => g (y + x))) 0)
      atTop (𝓝 (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter
          (fun c => ∀ r, c r ≠ 0),
        (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
          nestedInt a (List.ofFn (fun r => c r - 1)) (Rank.J a g) 0)) :=
    tendsto_finset_sum _ fun c _ =>
      (nested_prime_inner J P E hp hd hm hw hq ha hg (List.ofFn (fun r => c r - 1))).const_mul _
  -- the repeated places are negligible
  have hrest : Tendsto (fun k =>
      ∑ t ∈ (univ : Finset (Fin s → (boxAt (J k) P a).Place)).filter
        (fun t => ¬ Function.Injective t),
        (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter (fun c => ∀ r, c r ≠ 0),
          (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
            ((∏ r, coordLog (J k) (t r).val ^ c r / ((boxAt (J k) P a).p (t r) - 1)) *
              (commonAtoms (boxAt (J k) P a)).eval
                (fun x => g ((∑ r, coordLog (J k) (t r).val) + x))))) atTop (𝓝 0) := by
    have hz := non_injective_group_tendsto J P E hd hm hw hq ha hG0 s n Fk hFkb
    refine hz.congr' ?_
    filter_upwards [hGk] with k hk
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => ?_
    have hsum0 : (0:ℝ) ≤ ∑ r, coordLog (J k) (t r).val :=
      Finset.sum_nonneg fun r _ => coordLog_place_nonneg _ (t r)
    have : Fk k (∑ r, coordLog (J k) (t r).val)
        = (commonAtoms (boxAt (J k) P a)).eval
            (fun x => g ((∑ r, coordLog (J k) (t r).val) + x)) := by
      rw [hFkdef]
      simp only [if_pos hk, max_eq_left hsum0]
    rw [this]
  -- the limit value
  have hval : (∑ c ∈ (Finset.piAntidiag (univ : Finset (Fin s)) n).filter
        (fun c => ∀ r, c r ≠ 0),
      (Nat.multinomial (univ : Finset (Fin s)) c : ℝ) *
        nestedInt a (List.ofFn (fun r => c r - 1)) (Rank.J a g) 0)
      = (n.factorial : ℝ) * compSum s n * iterAvg a n (Rank.J a g) 0 := by
    rw [← multinomial_factorial_sum s n, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hpos : ∀ d ∈ List.ofFn c, 1 ≤ d := by
      intro d hd
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hd
      exact Nat.one_le_iff_ne_zero.mpr ((Finset.mem_filter.mp hc).2 r)
    have hsum : ∑ r : Fin s, c r = n := (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hc).1).1
    have hmap : (List.ofFn c).map (fun d => d - 1) = List.ofFn (fun r => c r - 1) := by
      rw [List.map_ofFn]
      rfl
    have hfac := nestedInt_factorial ha (List.ofFn c) hpos (Rank.J a g) hJ hJV 0 le_rfl
    rw [hmap] at hfac
    rw [hfac, List.map_ofFn, List.prod_ofFn, List.sum_ofFn, hsum]
    simp only [Function.comp_apply]
    ring
  rw [← hval]
  have := hmain.sub hrest
  rw [sub_zero] at this
  exact this

/-- A sum over all subsets, cut down to the sizes that can carry a
composition of `n`: a subset of more than `n` places contributes
nothing. -/
theorem powerset_to_sizes (C : Box) (n : ℕ) (F : Finset C.Place → ℝ)
    (hF : ∀ S : Finset C.Place, n < S.card → F S = 0) :
    ∑ S ∈ (univ : Finset C.Place).powerset, F S
      = ∑ s ∈ Finset.range (n+1),
          ∑ S ∈ Finset.powersetCard s (univ : Finset C.Place), F S := by
  classical
  have hT : ∀ s, n < s →
      (∑ S ∈ Finset.powersetCard s (univ : Finset C.Place), F S) = 0 := by
    intro s hs
    refine Finset.sum_eq_zero fun S hS => hF S ?_
    rw [(Finset.mem_powersetCard.mp hS).2]
    exact hs
  have hE : ∀ s, (univ : Finset C.Place).card < s →
      (∑ S ∈ Finset.powersetCard s (univ : Finset C.Place), F S) = 0 := by
    intro s hs
    refine Finset.sum_eq_zero fun S hS => ?_
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
    have h1 := Finset.card_le_card hsub
    rw [hcard] at h1
    exact absurd h1 (by omega)
  rw [Finset.sum_powerset]
  rcases le_total ((univ : Finset C.Place).card) n with h | h
  · refine Finset.sum_subset (Finset.range_subset.mpr (by omega)) fun s hs hs' => hE s ?_
    simp only [Finset.mem_range, not_lt] at hs hs'
    omega
  · refine (Finset.sum_subset (Finset.range_subset.mpr (by omega))
      fun s hs hs' => hT s ?_).symm
    simp only [Finset.mem_range, not_lt] at hs hs'
    omega

include E hp hd hm hw hq in
/-- The `n`-th coefficient of (21.4) in the limit: the sizes contribute
`n!` times the numbers of `cancelSeq` against one and the same `n`-fold
average of `J a g`. -/
theorem moment_limit (ha : 0 < a) {g : ℝ → ℝ} (hg : Rank.Test a g) (n : ℕ) :
    Tendsto (fun k => singleMoment (boxAt (J k) P a) (extension a g) n) atTop
      (𝓝 ((Nat.factorial n : ℝ) * cancelSeq n * iterAvg a n (Rank.J a g) 0)) := by
  classical
  have hsize : ∀ s ∈ Finset.range (n+1), Tendsto (fun k =>
      ∑ S ∈ Finset.powersetCard s (univ : Finset (boxAt (J k) P a).Place),
        ((-1:ℝ)^S.card * (∏ j ∈ S, 1/((boxAt (J k) P a).p j - 1)) *
          multiTerm (boxAt (J k) P a) S n *
          ((commonAtoms (boxAt (J k) P a)).eval
              (fun x => g ((∑ j ∈ S, coordLog (J k) j.val) + x))
            - corrSet (boxAt (J k) P a) g (∑ j ∈ S, coordLog (J k) j.val) S))) atTop
      (𝓝 (((-1:ℝ)^s / (Nat.factorial s : ℝ)) * ((Nat.factorial n : ℝ) * compSum s n *
        iterAvg a n (Rank.J a g) 0))) := by
    intro s _
    have hs : ((Nat.factorial s : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    have hmain := main_group_tendsto J P E hp hd hm hw hq ha hg n s
    have hcorr := corr_group_tendsto J P E hp hd hm hw hq ha hg n s
    have hlim := (hmain.sub hcorr).const_mul ((-1:ℝ)^s / (Nat.factorial s : ℝ))
    rw [sub_zero] at hlim
    refine hlim.congr fun k => ?_
    have hA : ∑ S ∈ Finset.powersetCard s (univ : Finset (boxAt (J k) P a).Place),
        ((-1:ℝ)^S.card * (∏ j ∈ S, 1/((boxAt (J k) P a).p j - 1)) *
          multiTerm (boxAt (J k) P a) S n *
          ((commonAtoms (boxAt (J k) P a)).eval
              (fun x => g ((∑ j ∈ S, coordLog (J k) j.val) + x))
            - corrSet (boxAt (J k) P a) g (∑ j ∈ S, coordLog (J k) j.val) S))
        = (-1:ℝ)^s *
            ((∑ S ∈ Finset.powersetCard s (univ : Finset (boxAt (J k) P a).Place),
              ((∏ j ∈ S, 1/((boxAt (J k) P a).p j - 1)) * multiTerm (boxAt (J k) P a) S n *
                (commonAtoms (boxAt (J k) P a)).eval
                  (fun x => g ((∑ j ∈ S, coordLog (J k) j.val) + x))))
            - (∑ S ∈ Finset.powersetCard s (univ : Finset (boxAt (J k) P a).Place),
              ((∏ j ∈ S, 1/((boxAt (J k) P a).p j - 1)) * multiTerm (boxAt (J k) P a) S n *
                corrSet (boxAt (J k) P a) g (∑ j ∈ S, coordLog (J k) j.val) S))) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [(Finset.mem_powersetCard.mp hS).2]
      ring
    rw [hA]
    field_simp
    ring
  have hsum := tendsto_finset_sum (Finset.range (n+1)) hsize
  have hval : ∑ s ∈ Finset.range (n+1), ((-1:ℝ)^s / (Nat.factorial s : ℝ)) *
      ((Nat.factorial n : ℝ) * compSum s n * iterAvg a n (Rank.J a g) 0)
      = (Nat.factorial n : ℝ) * cancelSeq n * iterAvg a n (Rank.J a g) 0 := by
    have hfactor : (Nat.factorial n : ℝ) *
        (∑ s ∈ Finset.range (n+1), ((-1:ℝ)^s / (Nat.factorial s : ℝ)) * compSum s n) *
          iterAvg a n (Rank.J a g) 0
        = ∑ s ∈ Finset.range (n+1), ((-1:ℝ)^s / (Nat.factorial s : ℝ)) *
            ((Nat.factorial n : ℝ) * compSum s n * iterAvg a n (Rank.J a g) 0) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [← cancelSeq_range (le_refl (n+1)), ← hfactor]
  rw [hval] at hsum
  refine hsum.congr fun k => ?_
  rw [moment_grouped (J k) P ha hg n]
  refine ((powerset_to_sizes (boxAt (J k) P a) n
    (fun S => ((-1:ℝ)^S.card * (∏ j ∈ S, 1/((boxAt (J k) P a).p j - 1)) *
      surjSum (boxAt (J k) P a) S n *
      ((commonAtoms (boxAt (J k) P a)).eval
          (fun x => g ((∑ j ∈ S, coordLog (J k) j.val) + x))
        - corrSet (boxAt (J k) P a) g (∑ j ∈ S, coordLog (J k) j.val) S))) ?_).trans ?_).symm
  · intro S hS
    simp only [surjSum_multinomial, multiTerm_eq_zero_of_card_lt _ S hS, mul_zero, zero_mul]
  · refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun S _ => ?_
    simp only [surjSum_multinomial]

/-- The limit value of `moment_limit` is the source jet of the paper: the
average of `g`, minus the average of `J a g`, and nothing beyond. -/
theorem source_value {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hg : Rank.Test a g) (n : ℕ) :
    (Nat.factorial n : ℝ) * cancelSeq n * iterAvg a n (Rank.J a g) 0
      = DiffTrace.sourceTest a g n := by
  rcases n with _ | n
  · have h0 : (Nat.factorial 0 : ℝ) * cancelSeq 0 * iterAvg a 0 (Rank.J a g) 0
        = Rank.J a g 0 := by
      rw [cancelSeq_zero]
      simp [iterAvg]
    rw [h0, Rank.J, DiffTrace.sourceTest]
    refine intervalIntegral.integral_congr fun x _ => ?_
    norm_num
  · rcases n with _ | m
    · have h1 : (Nat.factorial 1 : ℝ) * cancelSeq 1 * iterAvg a 1 (Rank.J a g) 0
          = -(shiftPow a 0 (Rank.J a g) 0) := by
        rw [cancelSeq_one]
        simp [iterAvg]
      rw [h1, source_one, shiftPow]
      simp only [pow_zero, one_mul, zero_add]
    · have hz2 : cancelSeq (m+1+1) = 0 := by rw [cancelSeq_eq]; norm_num
      rw [hz2, mul_zero, zero_mul, DiffTrace.sourceTest]
      simp

include E hp hd hm hw hq in
/-- Theorem 21.1's first coefficients, in the limit: the jet of (21.4)
converges to the source jet. -/
theorem first_coefficients_limit (ha : 0 < a) {g : ℝ → ℝ} (hg : Rank.Test a g) (n : ℕ) :
    Tendsto (fun k => singleMoment (boxAt (J k) P a) (extension a g) n) atTop
      (𝓝 (DiffTrace.sourceTest a g n)) := by
  rw [← source_value ha hg n]
  exact moment_limit J P E hp hd hm hw hq ha hg n


end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
