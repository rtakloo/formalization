import QuadraticTwists.SimpleZeroCost
import QuadraticTwists.ProfileRegroup

/-! §21.1. Apply the differentiated insertion estimate to the actual
squarefree coefficient transform for any pair of continuous profiles.
Neither a taper condition nor a sign restriction is used in this step. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve TraceError Cost Aggregate Filter Topology Finset Real Squarefree Typical

def pairError (B : Box) (w v : Divisor B.Place → ℝ)
    (S : Finset ℕ) (γ E : ℕ → ℝ) :=
  ∑ s ∈ S, γ s * ∑ m, ∑ n, Squarefree.coeff B.p w m * Squarefree.coeff B.p v n *
    (alpha B.J.D (HarmonicBox.ix B m) * alpha B.J.D (HarmonicBox.ix B n) *
      (∑ b ∈ (Nat.gcd (HarmonicBox.ix B m) (HarmonicBox.ix B n)).divisors,
        E (s * (HarmonicBox.ix B m / b * (HarmonicBox.ix B n / b)))))

theorem pair_regroup (B : Box) (hX : 0 < B.X) {w v : Divisor B.Place → ℝ}
    (hw : onBox B w) (hv : onBox B v)
    (S : Finset ℕ) (γ E : ℕ → ℝ) {F : ℝ} (h : ∀ s ∈ S, 0 < s ∧ (s:ℝ) ≤ F) :
    pairError B w v S γ E =
      insertionError S γ (profileSeq B w) (profileSeq B v) E B.X F := by
  rw [pairError,insertionError]
  conv_rhs => simp only [Finset.sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  let f := fun m n : ℕ => ∑ b ∈ (Nat.gcd m n).divisors, E (s * (m / b * (n / b)))
  have hsum := (profileSeq_two B hw hv f).trans
    (hecke_regroup hX (h s hs).1 (h s hs).2 (profileSeq B w) (profileSeq B v) E)
  refine (congrArg (γ s * ·) hsum).trans ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem pair_scale (B : Box) (w v : Divisor B.Place → ℝ)
    (S : Finset ℕ) (γ E : ℕ → ℝ) {C D : ℝ} (hc : 0 < C) (hd : 0 < D) :
    pairError B w v S γ E = C*D*pairError B (fun m => w m/C) (fun m => v m/D) S γ E := by
  have coeff_div (u : Divisor B.Place → ℝ) (A : ℝ) (m : Divisor B.Place) :
      Squarefree.coeff B.p (fun d => u d/A) m = Squarefree.coeff B.p u m / A := by
    simp only [Squarefree.coeff,applyTo,mul_div_assoc,Finset.sum_div]
  simp only [pairError,coeff_div,mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  field_simp

theorem profile_bound (w : ℝ → ℝ) (hw : ContinuousOn w (Set.Icc 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : Box, 1 < B.X → onBox B (fun d => profileOf B w d/C) := by
  obtain ⟨A,hA⟩ := (isCompact_Icc.image_of_continuousOn hw.abs).bddAbove
  let C := 1+|A|
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  intro B hX d
  change |profileOf B w d/C| ≤ cut B.p B.X d
  rw [profileOf,abs_div,abs_of_pos hc]
  unfold cut
  split
  · rename_i hx
    have hi : 1 ≤ Squarefree.index B.p d := by
      rw [← HarmonicBox.ix_cast]
      exact_mod_cast HarmonicBox.ix_pos B d
    have hmem : log (Squarefree.index B.p d) / log B.X ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg (log_nonneg hi) (log_pos hX).le,
        (div_le_one (log_pos hX)).mpr (log_le_log (zero_lt_one.trans_le hi) hx)⟩
    rw [one_mul,div_le_one hc]
    exact (hA (Set.mem_image_of_mem _ hmem)).trans
      ((le_abs_self A).trans (le_add_of_nonneg_left zero_le_one))
  · simp

theorem profile_growth_at (B : Box) (hX : 0 < B.X) (hK : B.X ≤ K B.J)
    {w : Divisor B.Place → ℝ} (hw : onBox B w) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    |profileSeq B w n| ≤ exp (4*Cost.zetaBound t)*K B.J^t := by
  have hk := hX.trans_le hK
  by_cases hz : profileSeq B w n = 0
  · rw [hz,abs_zero]
    positivity
  obtain ⟨m,_,_,hm⟩ := profileSeq_source B w n hz
  exact (hm.trans (profile_growth B hX ht hw m)).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow hX.le hK ht.le) (exp_pos _).le)

variable (J : ℕ → Instance) (P : Finset ℕ) {δ m a F : ℝ}
    (hd : 0 ≤ δ) (hm : 0 < m) (ha : 0 < a) (ha' : a < Residue.length δ)
    (hF : 1 ≤ F) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ m*K (J k)^δ)

include hd hm ha ha' hF hw hq

theorem profile_insertion (E : ℕ → ℕ → ℝ) (hE : TraceBound J E)
    (S : Finset ℕ) (γ : ℕ → ℕ → ℝ)
    (hS : ∀ s ∈ S, 0 < s ∧ (s:ℝ) ≤ F)
    {G : ℝ} (hg : ∀ k s, |γ k s| ≤ G)
    (w v : ℝ → ℝ) (hw' : ContinuousOn w (Set.Icc 0 1)) (hv' : ContinuousOn v (Set.Icc 0 1)) :
    Tendsto (fun k => let B := boxAt (J k) P a
      pairError B (profileOf B w) (profileOf B v) S (γ k) (E k)) atTop (𝓝 0) := by
  let B := fun k => boxAt (J k) P a
  have hX (k : ℕ) : 1 < (B k).X := one_lt_rpow ((weight_gt (J k)).trans_le
    (le_mul_of_one_le_right (zero_lt_one.trans (weight_gt _)).le (conductor_ge _))) ha
  obtain ⟨C,hC,hc⟩ := profile_bound w hw'
  obtain ⟨D,hD,hd'⟩ := profile_bound v hv'
  let u := fun k d => profileOf (B k) w d/C
  let z := fun k d => profileOf (B k) v d/D
  have hu (k) : onBox (B k) (u k) := hc _ (hX k)
  have hz (k) : onBox (B k) (z k) := hd' _ (hX k)
  let x := fun k => profileSeq (B k) (u k)
  let y := fun k => profileSeq (B k) (z k)
  have hG : 0 ≤ G := (abs_nonneg _).trans (hg 0 0)
  have ht : Tendsto (fun k => insertionError S (γ k) (x k) (y k) (E k) (B k).X F)
      atTop (𝓝 0) := by
    apply summed_error J hd hm ha ha' hF hw hq E hE Cost.divisorBound (fun _ => S)
    · refine ⟨1 + ∑ s ∈ S, G * √(s:ℝ),by positivity,Eventually.of_forall fun k => ?_⟩
      exact (sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hg k s)
        (sqrt_nonneg _)).trans (le_add_of_nonneg_left zero_le_one)
    · exact Eventually.of_forall fun k n hn => ⟨profileSeq_support _ (hu k) n hn,
        profileSeq_support _ (hz k) n hn⟩
    intro t ht
    refine ⟨exp (4*Cost.zetaBound t),exp_pos _,?_⟩
    filter_upwards [envelope J P hd hm ha ha' hw hq] with k hk
    exact ⟨profile_growth_at _ (zero_lt_one.trans (hX k)) hk.2.1 (hu k) ht,
      profile_growth_at _ (zero_lt_one.trans (hX k)) hk.2.1 (hz k) ht⟩
  have ht' := ht.const_mul (C*D)
  rw [mul_zero] at ht'
  apply ht'.congr
  intro k
  exact (congrArg (C*D*·) (pair_regroup _ (zero_lt_one.trans (hX k)) (hu k) (hz k)
    S (γ k) (E k) hS).symm).trans (pair_scale (B k) _ _ _ _ _ hC hD).symm

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
