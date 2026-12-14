import QuadraticTwists.MixedCost
import QuadraticTwists.MixedCoeff
import QuadraticTwists.TestedSecond
import QuadraticTwists.SharpRegroup
import QuadraticTwists.MixedEntry

/-! # Exact evaluation of a local Hecke insertion in the mixed moment

The common forbidden set gives the same prime coordinates and normalizer
for the two boxes. Their character coefficients remain distinct throughout
the diagonal evaluation and the regrouping of the signed error.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open TraceError Squarefree HarmonicBox Finset Real Aggregate

def crossRaw (R : Pair) (A : Box) :=
  ∑ m, ∑ n, sharp A.p A.X m * sharp A.p A.X n *
    (alpha R.D₁ (ix A m) * alpha R.D₂ (ix A n) *
      ∑ b ∈ (Nat.gcd (ix A m) (ix A n)).divisors,
        crossCoeff R.D₁ R.D₂ (ix A m / b * (ix A n / b)))

theorem mixed_support (R : Pair) (P : Finset ℕ) (a : ℝ)
    (h₁ : forbidden (Joint.first R) P = P) (h₂ : forbidden (Joint.second R) P = P) :
    (box (Joint.second R) P a).support = (box (Joint.first R) P a).support := by
  simp only [Box.support,box,h₁,h₂]
  rfl

theorem mixed_normalizer (R : Pair) (P : Finset ℕ) (a : ℝ)
    (h₁ : forbidden (Joint.first R) P = P) (h₂ : forbidden (Joint.second R) P = P) :
    (box (Joint.second R) P a).normalizer = (box (Joint.first R) P a).normalizer := by
  let h (U : Finset ℕ) := H (fun j : ↥U => (j.val:ℝ))
    (cut (fun j : ↥U => (j.val:ℝ)) (K (Joint.first R)^a))
  exact congrArg h (mixed_support R P a h₁ h₂)

namespace MixedTransport

def paired (A B : Box) (f : ℕ → ℕ → ℝ) :=
  ∑ m, ∑ n, sharp A.p A.X m * sharp B.p B.X n *
    (alpha A.J.D (ix A m) * alpha B.J.D (ix B n) * f (ix A m) (ix B n))

def kernel (R : Pair) (m n : ℕ) :=
  ∑ b ∈ (Nat.gcd m n).divisors, crossCoeff R.D₁ R.D₂ (m/b*(n/b))

def err (R : Pair) (s m n : ℕ) :=
  ∑ b ∈ (Nat.gcd m n).divisors, mixedError R (s*(m/b*(n/b)))

def entry (R : Pair) (s m n : ℕ) :=
  mean R.F (fun i => eigen R.F i s * (eigen R.F i m * eigen R.F i n) *
    (R.X.central i).re * (R.Y.central i).re)

theorem reindex (R : Pair) (P : Finset ℕ) (a : ℝ)
    (h₁ : forbidden (Joint.first R) P = P) (h₂ : forbidden (Joint.second R) P = P) :
    let A := box (Joint.first R) P a
    let B := box (Joint.second R) P a
    paired A B (kernel R) = crossRaw R A := by
  intro A B
  let w (U : Finset ℕ) := fun j : ↥U => (j.val : ℝ)
  let u (U : Finset ℕ) (n : Divisor ↥U) := encode U (fun j => if n j then 1 else 0)
  let h (U : Finset ℕ) := ∑ m, ∑ n, sharp A.p A.X m * sharp (w U) A.X n *
    (alpha R.D₁ (ix A m) * alpha R.D₂ (u U n) * kernel R (ix A m) (u U n))
  exact congrArg h (mixed_support R P a h₁ h₂)

theorem sharp_two (A B : Box) (f : ℕ → ℕ → ℝ) :
    paired A B f = ∑ m ∈ indices A.X, ∑ n ∈ indices B.X,
      sharpSeq A m * sharpSeq B n * (1/√((m:ℝ)*n)) * f m n := by
  let a := fun m => sharp A.p A.X m * alpha A.J.D (ix A m)
  let b := fun n => sharp B.p B.X n * alpha B.J.D (ix B n)
  calc
    _ = ∑ m, a m * (∑ n, b n * f (ix A m) (ix B n)) := by
      simp_rw [paired,Finset.mul_sum]
      exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => by unfold a b; ring
    _ = ∑ m ∈ indices A.X, sharpSeq A m / √(m:ℝ) * (∑ n, b n * f m (ix B n)) :=
      sharpSeq_test A (fun m => ∑ n, b n * f m (ix B n))
    _ = _ := by
      refine sum_congr rfl fun m _ => ?_
      unfold b
      rw [sharpSeq_test B (f m),Finset.mul_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [Real.sqrt_mul (Nat.cast_nonneg _)]
      ring

theorem entry_eq (R : Pair) (H : SecondStart.Hecke)
    {s m n : ℕ} (hs : 0 < s) (hm : 0 < m) (hn : 0 < n)
    (hc : s.Coprime m) (hd : s.Coprime n) :
    entry R s m n = 4*Lproduct R*crossCoeff R.D₁ R.D₂ s * kernel R m n + err R s m n := by
  have hv : (m.divisors.filter (fun b => b ∣ n)) = (m.gcd n).divisors := by
    ext b
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,hm.ne',
      (Nat.gcd_pos_of_pos_left n hm).ne',ne_eq,not_false_eq_true,and_true]
  have he (i : Fin R.F.d) : eigen R.F i s * (eigen R.F i m * eigen R.F i n) =
      ∑ b ∈ (m.gcd n).divisors, eigen R.F i (s*(m/b*(n/b))) := by
    rw [H _ i m n hm hn,← sum_filter,hv,mul_sum]
    refine sum_congr rfl fun b hb => ?_
    obtain ⟨_,_,hr,hc'⟩ := SharpDiagonal.reduced hm hn hc hd hb
    exact (eigen_coprime H R.F i hs hr hc').symm
  have hmain : 4*Lproduct R*crossCoeff R.D₁ R.D₂ s * kernel R m n =
      ∑ b ∈ (m.gcd n).divisors, mixedMain R (s*(m/b*(n/b))) := by
    rw [kernel,mul_sum]
    refine sum_congr rfl fun b hb => ?_
    obtain ⟨_,_,_,hc'⟩ := SharpDiagonal.reduced hm hn hc hd hb
    rw [mixedMain_eq,crossCoeff_coprime _ _ hc',mul_assoc]
  rw [hmain,err,← sum_add_distrib]
  simp only [entry,mixedError,add_sub_cancel,mean,he,sum_mul,mul_sum]
  exact sum_comm

theorem paired_eq (R : Pair) (P : Finset ℕ) {a : ℝ} (ha : 0 < a)
    (H : SecondStart.Hecke) (h₁ : forbidden (Joint.first R) P = P)
    (h₂ : forbidden (Joint.second R) P = P) {s : ℕ} {L : ℝ}
    (hs : LocalIndex P s) (hL : (s:ℝ) ≤ L) :
    let A := box (Joint.first R) P a
    let B := box (Joint.second R) P a
    paired A B (entry R s) = 4*Lproduct R*crossCoeff R.D₁ R.D₂ s * crossRaw R A +
      ∑ t ∈ indices (L*A.X^2),
        Cost.rawCoeff (sharpSeq A) (sharpSeq B) A.X s t * mixedError R t := by
  intro A B
  have he : paired A B (err R s) = ∑ t ∈ indices (L*A.X^2),
      Cost.rawCoeff (sharpSeq A) (sharpSeq B) A.X s t * mixedError R t := by
    rw [sharp_two]
    have hX : 0 < A.X := lt_of_lt_of_le zero_lt_one (valid _ _ ha)
    exact hecke_regroup hX hs.1 hL (sharpSeq A) (sharpSeq B) (mixedError R)
  have hr : paired A B (kernel R) = crossRaw R A := reindex R P a h₁ h₂
  rw [← he,← hr]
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
    (H : SecondStart.Hecke) (h₁ : forbidden (Joint.first R) P = P)
    (h₂ : forbidden (Joint.second R) P = P) (r : ℕ) (S : Finset ℕ) (γ : ℕ → ℝ)
    (ht : ∀ i, eigen R.F i r * test (Joint.first R) P i * test (Joint.second R) P i =
      ∑ s ∈ S, γ s * eigen R.F i s) :
    let A := box (Joint.first R) P a
    let B := box (Joint.second R) P a
    mean R.F (fun i => eigen R.F i r * (A.value i * B.value i)) =
      (∑ s ∈ S, γ s * paired A B (entry R s)) / (4*A.normalizer^2) := by
  intro A B
  have hn : B.normalizer = A.normalizer := mixed_normalizer R P a h₁ h₂
  have he (i : Fin R.F.d) : eigen R.F i r * (A.value i * B.value i) =
      ((∑ s ∈ S, γ s * eigen R.F i s) *
        (mix (sharp A.p A.X) A.monomial i * mix (sharp B.p B.X) B.monomial i) *
        (R.X.central i).re * (R.Y.central i).re) / (4*A.normalizer^2) := by
    rw [← ht,Box.value,Box.value,Box.moll,Box.moll,hn]
    change eigen R.F i r * ((R.X.central i).re *
      (test (Joint.first R) P i * mix (sharp A.p A.X) A.monomial i / (2*A.normalizer)) *
      ((R.Y.central i).re *
      (test (Joint.second R) P i * mix (sharp B.p B.X) B.monomial i / (2*A.normalizer)))) = _
    ring
  unfold paired entry mean
  simp_rw [he,← mul_div_assoc]
  rw [← sum_div]
  refine congrArg (fun x : ℝ => x / (4*A.normalizer^2)) ?_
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

end MixedTransport

/-- The mixed mean has one scalar main term and the signed grouped trace
error. The expansion of the local test can use arbitrary real coefficients. -/
theorem mixed_transport (R : Pair) (P : Finset ℕ) {a : ℝ} (ha : 0 < a)
    (H : SecondStart.Hecke) (h₁ : forbidden (Joint.first R) P = P)
    (h₂ : forbidden (Joint.second R) P = P) (r : ℕ) (S : Finset ℕ) (γ : ℕ → ℝ)
    {L : ℝ} (hs : ∀ s ∈ S, LocalIndex P s ∧ (s:ℝ) ≤ L)
    (ht : ∀ i, eigen R.F i r * test (Joint.first R) P i * test (Joint.second R) P i =
      ∑ s ∈ S, γ s * eigen R.F i s) :
    let A := box (Joint.first R) P a
    let B := box (Joint.second R) P a
    mean R.F (fun i => eigen R.F i r * (A.value i * B.value i)) =
      (4*Lproduct R*(∑ s ∈ S, γ s * crossCoeff R.D₁ R.D₂ s)*crossRaw R A +
        mixedCorrection R P a S γ L)/(4*A.normalizer^2) := by
  intro A B
  have he : mean R.F (fun i => eigen R.F i r * (A.value i * B.value i)) =
      (∑ s ∈ S, γ s * MixedTransport.paired A B (MixedTransport.entry R s)) /
        (4*A.normalizer^2) := MixedTransport.expand R P a H h₁ h₂ r S γ ht
  rw [he]
  refine congrArg (fun x : ℝ => x / (4*A.normalizer^2)) ?_
  rw [mixedCorrection,Finset.mul_sum,Finset.sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun s h => ?_
  have hsplit := MixedTransport.paired_eq R P ha H h₁ h₂ (hs s h).1 (hs s h).2
  dsimp only at hsplit
  rw [hsplit,mul_add]
  refine congrArg₂ (· + ·) ?_ rfl
  unfold A
  ring

end QuadraticTwists.Arithmetic.Sieve
