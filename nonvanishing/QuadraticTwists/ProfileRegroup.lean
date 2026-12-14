import QuadraticTwists.SharpRegroup
import QuadraticTwists.SharpGrowth
import QuadraticTwists.TraceBounds

/-! # Trace error for varying mollifier profiles

The argument for the sharp cutoff in §10 extends to two independent
real profiles bounded in absolute value by that cutoff. Both profiles
can vary with the weight and character. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open TraceError Finset Real Aggregate Squarefree Filter Topology

def profileSeq (B : Box) (w : Divisor B.Place → ℝ) (n : ℕ) : ℝ :=
  ∑ m : Divisor B.Place, if HarmonicBox.ix B m = n then
    Squarefree.coeff B.p w m * (B.J.D.value n).re else 0

theorem profileSeq_sharp (B : Box) : profileSeq B (cut B.p B.X) = sharpSeq B := rfl

theorem profileSeq_ix (B : Box) (w : Divisor B.Place → ℝ) (m : Divisor B.Place) :
    profileSeq B w (HarmonicBox.ix B m) =
      Squarefree.coeff B.p w m * (B.J.D.value (HarmonicBox.ix B m)).re := by
  simp [profileSeq,(HarmonicBox.ix_inj B).eq_iff]

/-- Each nonzero value has a unique source, and the character costs
at most one. -/
theorem profileSeq_source (B : Box) (w : Divisor B.Place → ℝ) (n : ℕ)
    (hn : profileSeq B w n ≠ 0) :
    ∃ m, HarmonicBox.ix B m = n ∧ Squarefree.coeff B.p w m ≠ 0 ∧
      |profileSeq B w n| ≤ |Squarefree.coeff B.p w m| := by
  obtain ⟨m,_,hm⟩ := exists_ne_zero_of_sum_ne_zero hn
  split at hm
  · rename_i he
    refine ⟨m,he,left_ne_zero_of_mul hm,?_⟩
    rw [← he,profileSeq_ix,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((Complex.abs_re_le_norm _).trans (B.J.D.χ.norm_le_one _))
  · exact (hm rfl).elim

theorem profileSeq_support (B : Box) {w : Divisor B.Place → ℝ} (hw : onBox B w)
    (n : ℕ) (hn : n ∉ indices B.X) : profileSeq B w n = 0 := by
  by_contra hh
  obtain ⟨m,rfl,hm,_⟩ := profileSeq_source B w n hh
  exact hn (mem_Icc.mpr
    ⟨HarmonicBox.ix_pos B m,Nat.le_floor (onBox_support B hw m hm)⟩)

theorem profileSeq_growth (J : Instance) (P : Finset ℕ) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {w : Divisor (box J P a).Place → ℝ} (hw : onBox (box J P a) w) (n : ℕ) :
    |profileSeq (box J P a) w n| ≤ exp (4 * Cost.zetaBound (t/a)) * K J^t := by
  have hk := zero_lt_one.trans (weight_gt J)
  by_cases hz : profileSeq (box J P a) w n = 0
  · rw [hz,abs_zero]
    positivity
  obtain ⟨m,_,_,hm⟩ := profileSeq_source _ w n hz
  apply hm.trans
  have h := profile_growth _ (zero_lt_one.trans_le (valid J P ha)) (div_pos ht ha) hw m
  have hpow : (box J P a).X^(t/a) = K J^t := by
    change (K J^a)^(t/a) = _
    rw [← Real.rpow_mul hk.le,mul_div_cancel₀ _ ha.ne']
  exact h.trans_eq (by rw [hpow])

theorem profileSeq_test (B : Box) {w : Divisor B.Place → ℝ} (hw : onBox B w)
    (f : ℕ → ℝ) :
    (∑ m, Squarefree.coeff B.p w m * alpha B.J.D (HarmonicBox.ix B m) * f (HarmonicBox.ix B m)) =
      ∑ n ∈ indices B.X, profileSeq B w n / √(n:ℝ) * f n := by
  simp_rw [profileSeq,Finset.sum_div,Finset.sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  by_cases h : Squarefree.coeff B.p w m = 0
  · simp [h]
  have hi : HarmonicBox.ix B m ∈ indices B.X :=
    mem_Icc.mpr ⟨HarmonicBox.ix_pos B m,Nat.le_floor (onBox_support B hw m h)⟩
  rw [sum_eq_single_of_mem _ hi]
  · rw [if_pos rfl,alpha,mul_div_assoc]
  · intro n _ hn
    simp [Ne.symm hn]

theorem profileSeq_two (B : Box) {w v : Divisor B.Place → ℝ} (hw : onBox B w)
    (hv : onBox B v) (f : ℕ → ℕ → ℝ) :
    (∑ m, ∑ n, Squarefree.coeff B.p w m * Squarefree.coeff B.p v n *
      (alpha B.J.D (HarmonicBox.ix B m) * alpha B.J.D (HarmonicBox.ix B n) *
        f (HarmonicBox.ix B m) (HarmonicBox.ix B n))) =
    ∑ m ∈ indices B.X, ∑ n ∈ indices B.X,
      profileSeq B w m * profileSeq B v n * (1/√((m:ℝ)*n)) * f m n := by
  let a := fun m => Squarefree.coeff B.p w m * alpha B.J.D (HarmonicBox.ix B m)
  let b := fun n => Squarefree.coeff B.p v n * alpha B.J.D (HarmonicBox.ix B n)
  calc
    _ = ∑ m, a m * (∑ n, b n * f (HarmonicBox.ix B m) (HarmonicBox.ix B n)) := by
      simp_rw [Finset.mul_sum]
      exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => by unfold a b; ring
    _ = ∑ m ∈ indices B.X, profileSeq B w m / √(m:ℝ) *
        (∑ n, b n * f m (HarmonicBox.ix B n)) :=
      profileSeq_test B hw (fun m => ∑ n, b n * f m (HarmonicBox.ix B n))
    _ = _ := by
      refine sum_congr rfl fun m _ => ?_
      unfold b
      rw [profileSeq_test B hv (f m),Finset.mul_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [Real.sqrt_mul (Nat.cast_nonneg _)]
      ring

/-- The multiplier can be any finite test with positive indices and a
common bound F. No restriction on the signs of its coefficients enters. -/
theorem profile_regroup_pair (J : Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a)
    (w : Divisor (box J P a).Place → ℝ) (hw : onBox (box J P a) w)
    (v : Divisor (box J P a).Place → ℝ) (hv : onBox (box J P a) v)
    (S : Finset ℕ) (γ : ℕ → ℝ) {F : ℝ} (h : ∀ s ∈ S, 0 < s ∧ (s:ℝ) ≤ F) :
    let B := box J P a
    (∑ s ∈ S, γ s * ∑ m, ∑ n, Squarefree.coeff B.p w m * Squarefree.coeff B.p v n *
      (alpha J.D (HarmonicBox.ix B m) * alpha J.D (HarmonicBox.ix B n) *
        (∑ b ∈ (Nat.gcd (HarmonicBox.ix B m) (HarmonicBox.ix B n)).divisors,
          squareError J (s * (HarmonicBox.ix B m / b * (HarmonicBox.ix B n / b)))))) =
    Cost.rawCorrection S γ (profileSeq B w) (profileSeq B v) J F a := by
  intro B
  rw [Cost.rawCorrection,Cost.radius]
  conv_rhs => simp only [Finset.sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  let E := fun m n : ℕ => ∑ b ∈ (Nat.gcd m n).divisors, squareError J (s * (m / b * (n / b)))
  have hsum := (profileSeq_two B hw hv E).trans
    (hecke_regroup (zero_lt_one.trans_le (valid J P ha)) (h s hs).1 (h s hs).2
      (profileSeq B w) (profileSeq B v) (squareError J))
  refine (congrArg (γ s * ·) hsum).trans ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem profile_regroup_all (J : Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a)
    (w : Divisor (box J P a).Place → ℝ) (hw : onBox (box J P a) w)
    (S : Finset ℕ) (γ : ℕ → ℝ) {F : ℝ} (h : ∀ s ∈ S, 0 < s ∧ (s:ℝ) ≤ F) :
    let B := box J P a
    (∑ s ∈ S, γ s * ∑ m, ∑ n, Squarefree.coeff B.p w m * Squarefree.coeff B.p w n *
      (alpha J.D (HarmonicBox.ix B m) * alpha J.D (HarmonicBox.ix B n) *
        (∑ b ∈ (Nat.gcd (HarmonicBox.ix B m) (HarmonicBox.ix B n)).divisors,
          squareError J (s * (HarmonicBox.ix B m / b * (HarmonicBox.ix B n / b)))))) =
    Cost.rawCorrection S γ (profileSeq B w) (profileSeq B w) J F a :=
  profile_regroup_pair J P ha w hw w hw S γ h

variable (J : ℕ → Instance) {δ M a : ℝ}

/-- The unnormalized estimate works for two different profiles.
The excluded sets, test supports and coefficients may all vary, with
a common length multiplier L and an eventual weighted norm bound. -/
theorem profile_insertion (P : ℕ → Finset ℕ) (H : SquareTrace.External) (F : Active.Fourier)
    (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a) (ha' : a < (1-2*δ)/3)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (w v : ∀ k, Divisor (box (J k) (P k) a).Place → ℝ)
    (hon : ∀ k, onBox (box (J k) (P k) a) (w k))
    (hon' : ∀ k, onBox (box (J k) (P k) a) (v k))
    {L : ℝ} (hL : 1 ≤ L) (S : ℕ → Finset ℕ) (γ : ℕ → ℕ → ℝ)
    (hg : ∃ G : ℝ, 0 < G ∧ ∀ᶠ k in atTop, ∑ s ∈ S k, |γ k s| * √(s:ℝ) ≤ G) :
    Tendsto (fun k => let B := box (J k) (P k) a
      Cost.rawCorrection (S k) (γ k) (profileSeq B (w k)) (profileSeq B (v k)) (J k) L a)
        atTop (𝓝 0) := by
  let x := fun k => profileSeq (box (J k) (P k) a) (w k)
  let y := fun k => profileSeq (box (J k) (P k) a) (v k)
  have hu (t : ℝ) (ht : 0 < t) : ∃ B : ℝ, 0 < B ∧ ∀ᶠ k in atTop,
      (∀ n, |x k n| ≤ B*K (J k)^t) ∧ (∀ n, |y k n| ≤ B*K (J k)^t) :=
    ⟨exp (4 * Cost.zetaBound (t/a)),exp_pos _,Eventually.of_forall fun k =>
      ⟨profileSeq_growth _ _ ha ht (hon k),profileSeq_growth _ _ ha ht (hon' k)⟩⟩
  have hh := Cost.vanishing_cost hm hL hd ha ha' Cost.divisorBound
    (fun _ _ hη he => TraceBounds.equation_2_1 hη he H F) J S γ x y hw hs hq hg hu
  exact hh.congr' (Eventually.of_forall fun k =>
    (Cost.correction_eq (J k) (profileSeq_support _ (hon k))
      (profileSeq_support _ (hon' k))).symm)

theorem profile_insertion_normalized (P : Finset ℕ) (H : SquareTrace.External)
    (F : Active.Fourier) (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a) (ha' : a < (1-2*δ)/3)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (w : ∀ k, Divisor (box (J k) P a).Place → ℝ)
    (hon : ∀ k, onBox (box (J k) P a) (w k))
    {L : ℝ} (hL : 1 ≤ L) (S : Finset ℕ) (γ : Instance → ℕ → ℝ)
    {G : ℝ} (hg : ∀ j s, |γ j s| ≤ G) :
    Tendsto (fun k => let B := box (J k) P a
      Cost.rawCorrection S (γ (J k)) (profileSeq B (w k)) (profileSeq B (w k)) (J k) L a /
        (4*B.normalizer^2)) atTop (𝓝 0) := by
  have hG : 0 ≤ G := (abs_nonneg _).trans (hg (J 0) 0)
  have hu := profile_insertion J (fun _ => P) H F hd hm ha ha' hw hs hq w w hon hon hL
    (fun _ => S) (fun k => γ (J k)) (by
      refine ⟨1 + ∑ s ∈ S, G * √(s:ℝ),by positivity,Eventually.of_forall fun k => ?_⟩
      exact (sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hg (J k) s)
        (sqrt_nonneg _)).trans (le_add_of_nonneg_left zero_le_one))
  have ht := hu.norm
  rw [norm_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards with k
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_div]
  apply div_le_self (abs_nonneg _)
  have hn := h_one (box (J k) P a) (valid _ _ ha)
  apply le_trans _ (le_abs_self _)
  nlinarith

end QuadraticTwists.Arithmetic.Sieve
