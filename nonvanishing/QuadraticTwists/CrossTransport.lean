import QuadraticTwists.CrossError
import QuadraticTwists.MixedTransport
import QuadraticTwists.ProfileSecond

/-! Exact Hecke splitting for different conductor supports, extending MixedTransport. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.CrossTransport
open TraceError Squarefree HarmonicBox Finset Real Aggregate MixedTransport

def paired (A B : Box) (w : Divisor A.Place → ℝ) (v : Divisor B.Place → ℝ) (f : ℕ → ℕ → ℝ) :=
  ∑ m, ∑ n, Squarefree.coeff A.p w m * Squarefree.coeff B.p v n *
    (alpha A.J.D (ix A m) * alpha B.J.D (ix B n) * f (ix A m) (ix B n))

theorem two (A B : Box) {w : Divisor A.Place → ℝ} {v : Divisor B.Place → ℝ} (hw : onBox A w)
    (hv : onBox B v) (f : ℕ → ℕ → ℝ) :
    (∑ m, ∑ n, Squarefree.coeff A.p w m * Squarefree.coeff B.p v n *
      (alpha A.J.D (HarmonicBox.ix A m) * alpha B.J.D (HarmonicBox.ix B n) *
        f (HarmonicBox.ix A m) (HarmonicBox.ix B n))) =
    ∑ m ∈ indices A.X, ∑ n ∈ indices B.X,
      profileSeq A w m * profileSeq B v n * (1/√((m:ℝ)*n)) * f m n := by
  let a := fun m => Squarefree.coeff A.p w m * alpha A.J.D (HarmonicBox.ix A m)
  let b := fun n => Squarefree.coeff B.p v n * alpha B.J.D (HarmonicBox.ix B n)
  calc
    _ = ∑ m, a m * (∑ n, b n * f (HarmonicBox.ix A m) (HarmonicBox.ix B n)) := by
      simp_rw [Finset.mul_sum]
      exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => by unfold a b; ring
    _ = ∑ m ∈ indices A.X, profileSeq A w m / √(m:ℝ) *
        (∑ n, b n * f m (HarmonicBox.ix B n)) :=
      profileSeq_test A hw (fun m => ∑ n, b n * f m (HarmonicBox.ix B n))
    _ = _ := by
      refine sum_congr rfl fun m _ => ?_
      unfold b
      rw [profileSeq_test B hv (f m),Finset.mul_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [Real.sqrt_mul (Nat.cast_nonneg _)]
      ring

theorem paired_eq (R : Pair) (P : Finset ℕ) {a : ℝ} (ha : 0 < a)
    (H : SecondStart.Hecke)
    (w : Divisor (box (Joint.first R) P a).Place → ℝ)
    (v : Divisor (box (Joint.second R) P a).Place → ℝ)
    (hw : onBox (box (Joint.first R) P a) w) (hv : onBox (box (Joint.second R) P a) v) {s : ℕ} {L : ℝ}
    (hs : LocalIndex P s) (hL : (s:ℝ) ≤ L) :
    let A := box (Joint.first R) P a
    let B := box (Joint.second R) P a
    paired A B w v (entry R s) = 4*Lproduct R*crossCoeff R.D₁ R.D₂ s * paired A B w v (kernel R) +
      ∑ t ∈ indices (L*A.X^2),
        Cost.rawCoeff (profileSeq A w) (profileSeq B v) A.X s t * mixedError R t := by
  intro A B
  have he : paired A B w v (err R s) = ∑ t ∈ indices (L*A.X^2),
      Cost.rawCoeff (profileSeq A w) (profileSeq B v) A.X s t * mixedError R t := by
    unfold paired
    rw [two A B hw hv]
    have hX : 0 < A.X := lt_of_lt_of_le zero_lt_one (valid _ _ ha)
    exact hecke_regroup hX hs.1 hL (profileSeq A w) (profileSeq B v) (mixedError R)
  rw [← he]
  unfold paired
  simp only [Finset.mul_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [entry_eq R H hs.1 (ix_pos A m) (ix_pos B n)
    (local_index_coprime A m hs.2) (local_index_coprime B n hs.2)]
  ring

theorem expand (R : Pair) (P : Finset ℕ) (a : ℝ)
    (H : SecondStart.Hecke)
    (w : Divisor (box (Joint.first R) P a).Place → ℝ)
    (v : Divisor (box (Joint.second R) P a).Place → ℝ) (g : Fin R.F.d → ℝ) (S : Finset ℕ) (γ : ℕ → ℝ)
    (ht : ∀ i, g i * test (Joint.first R) P i * test (Joint.second R) P i =
      ∑ s ∈ S, γ s * eigen R.F i s) :
    let A := box (Joint.first R) P a
    let B := box (Joint.second R) P a
    mean R.F (fun i => g i * (A.profileValue w i * B.profileValue v i)) =
      (∑ s ∈ S, γ s * paired A B w v (entry R s)) / (4*A.normalizer*B.normalizer) := by
  intro A B
  have he (i : Fin R.F.d) : g i * (A.profileValue w i * B.profileValue v i) =
      ((∑ s ∈ S, γ s * eigen R.F i s) *
        (mix (Squarefree.coeff A.p w) A.monomial i * mix (Squarefree.coeff B.p v) B.monomial i) *
        (R.X.central i).re * (R.Y.central i).re) / (4*A.normalizer*B.normalizer) := by
    rw [← ht,Box.profileValue_eq,Box.profileValue_eq]
    change g i * ((R.X.central i).re *
      (test (Joint.first R) P i * mix (Squarefree.coeff A.p w) A.monomial i / (2*A.normalizer)) *
      ((R.Y.central i).re *
      (test (Joint.second R) P i * mix (Squarefree.coeff B.p v) B.monomial i / (2*B.normalizer)))) = _
    ring
  unfold paired entry mean
  simp_rw [he,← mul_div_assoc]
  rw [← sum_div]
  refine congrArg (fun x : ℝ => x / (4*A.normalizer*B.normalizer)) ?_
  simp_rw [mix,sum_mul,mul_sum,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n _ => sum_congr rfl fun i _ => ?_
  rw [monomial_eq A m H i,monomial_eq B n H i]
  rw [show eigen A.J.F i (ix A m) = eigen R.F i (ix A m) from rfl,
    show eigen B.J.F i (ix B n) = eigen R.F i (ix B n) from rfl]
  ring

theorem split (R : Pair) (P : Finset ℕ) {a : ℝ} (ha : 0 < a)
    (H : SecondStart.Hecke)
    (w : Divisor (box (Joint.first R) P a).Place → ℝ)
    (v : Divisor (box (Joint.second R) P a).Place → ℝ)
    (hw : onBox (box (Joint.first R) P a) w) (hv : onBox (box (Joint.second R) P a) v) (g : Fin R.F.d → ℝ) (S : Finset ℕ) (γ : ℕ → ℝ)
    {L : ℝ} (hs : ∀ s ∈ S, LocalIndex P s ∧ (s:ℝ) ≤ L)
    (ht : ∀ i, g i * test (Joint.first R) P i * test (Joint.second R) P i =
      ∑ s ∈ S, γ s * eigen R.F i s) :
    let A := box (Joint.first R) P a
    let B := box (Joint.second R) P a
    mean R.F (fun i => g i * (A.profileValue w i * B.profileValue v i)) =
      (4*Lproduct R*(∑ s ∈ S, γ s * crossCoeff R.D₁ R.D₂ s)*paired A B w v (kernel R) +
        profileError R P S γ L a w v)/(4*A.normalizer*B.normalizer) := by
  intro A B
  rw [expand R P a H w v g S γ ht]
  refine congrArg (fun x : ℝ => x / (4*A.normalizer*B.normalizer)) ?_
  rw [profileError]
  conv_rhs =>
    arg 2
    simp only [Cost.grouped, Finset.sum_mul]
    rw [sum_comm]
  rw [Finset.mul_sum,Finset.sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun s h => ?_
  have hsplit := paired_eq R P ha H w v hw hv (hs s h).1 (hs s h).2
  dsimp only at hsplit
  rw [hsplit,mul_add,Finset.mul_sum]
  refine congrArg₂ (· + ·) (by ring) ?_
  refine sum_congr rfl fun t ht' => ?_
  have hpos : 0 < t := (mem_Icc.mp ht').1
  rw [Cost.regroup hpos (profileSeq_support A hw) (profileSeq_support B hv),mul_assoc]
  rfl

open Filter Topology

theorem spectral_remainder (R : ℕ → Pair) (P S : Finset ℕ) (γ : ℕ → ℕ → ℝ)
    {G : ℝ} (hg : 0 ≤ G) (hγ : ∀ᶠ k in atTop, ∑ s ∈ S, |γ k s| * √(s:ℝ) ≤ G)
    (A : DoublePoisson.Formula) (H : FirstMoment.External) (hh : SecondStart.Hecke)
    (F : QuadraticTwists.Active.Fourier)
    {δ M a L : ℝ} (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a)
    (ha' : a < (1-2*δ)/4) (hl : 1 ≤ L)
    (hk : Tendsto (fun k => K (left (R k))) atTop atTop)
    (hi : ∀ᶠ k in atTop, ((R k).D₁.q:ℝ) ≤ M*K (left (R k))^δ)
    (hj : ∀ᶠ k in atTop, ((R k).D₂.q:ℝ) ≤ M*K (left (R k))^δ)
    (w : ∀ k, Divisor (box (Joint.first (R k)) P a).Place → ℝ)
    (v : ∀ k, Divisor (box (Joint.second (R k)) P a).Place → ℝ)
    (hw : ∀ k, onBox (box (Joint.first (R k)) P a) (w k))
    (hv : ∀ k, onBox (box (Joint.second (R k)) P a) (v k))
    (g : ∀ k, Fin (R k).F.d → ℝ)
    (hs : ∀ s ∈ S, LocalIndex P s ∧ (s:ℝ) ≤ L)
    (ht : ∀ k i, g k i * test (Joint.first (R k)) P i * test (Joint.second (R k)) P i =
      ∑ s ∈ S, γ k s * eigen (R k).F i s) :
    Tendsto (fun k =>
      let X := box (Joint.first (R k)) P a
      let Y := box (Joint.second (R k)) P a
      mean (R k).F (fun i => g k i * (X.profileValue (w k) i * Y.profileValue (v k) i)) -
      4*Lproduct (R k)*(∑ s ∈ S, γ k s * crossCoeff (R k).D₁ (R k).D₂ s) *
        paired X Y (w k) (v k) (kernel (R k)) / (4*X.normalizer*Y.normalizer)) atTop (𝓝 0) := by
  have he := (profile_error_limit R P S γ hg hγ A H hh F hd hm ha ha' hl hk hi hj w v hw hv).norm
  rw [norm_zero] at he
  apply squeeze_zero_norm' _ he
  filter_upwards with k
  have hsplit := split (R k) P ha hh (w k) (v k) (hw k) (hv k) (g k) S (γ k) hs (ht k)
  dsimp only at hsplit ⊢
  rw [hsplit,add_div,add_sub_cancel_left,Real.norm_eq_abs,Real.norm_eq_abs,abs_div]
  apply div_le_self (abs_nonneg _)
  refine le_trans ?_ (le_abs_self _)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (h_one _ (valid _ _ ha)))
    (h_one _ (valid _ _ ha))

end QuadraticTwists.Arithmetic.Sieve.CrossTransport
