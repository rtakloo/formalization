import QuadraticTwists.SharpSecond
import QuadraticTwists.TestedLinear

/-! # The harmonic second moment with a finite local Hecke test, §10 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Finset Real Squarefree TraceError HarmonicBox

/-- A positive Hecke index supported at the test primes is coprime to
all the reduced indices left after applying the Hecke product relation. -/
theorem shifted_hecke_entry (J : Instance) (H : SecondStart.Hecke)
    {s m n : ℕ} (hs : 0 < s) (hm : 0 < m) (hn : 0 < n)
    (hc : s.Coprime m) (hd : s.Coprime n) :
    mean J.F (fun i => eigen J.F i s * (eigen J.F i m * eigen J.F i n) *
        (central J i)^2) =
      (∑ b ∈ (m.gcd n).divisors, squareMain J (s*(m/b*(n/b)))) +
      ∑ b ∈ (m.gcd n).divisors, squareError J (s*(m/b*(n/b))) := by
  have hv : (m.divisors.filter (fun b => b ∣ n)) = (m.gcd n).divisors := by
    ext b
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,hm.ne',
      (Nat.gcd_pos_of_pos_left n hm).ne',ne_eq,not_false_eq_true,and_true]
  have he (i : Fin J.F.d) : eigen J.F i s * (eigen J.F i m * eigen J.F i n) =
      ∑ b ∈ (m.gcd n).divisors, eigen J.F i (s*(m/b*(n/b))) := by
    rw [H _ i m n hm hn,← sum_filter,hv,mul_sum]
    refine sum_congr rfl fun b hb => ?_
    obtain ⟨_,_,hr,hc'⟩ := SharpDiagonal.reduced hm hn hc hd hb
    exact (eigen_coprime H J.F i hs hr hc').symm
  rw [← sum_add_distrib]
  simp only [squareError,add_sub_cancel,mean,he,sum_mul,mul_sum]
  exact sum_comm

/-- The shifted matrix entry includes both the logarithmic shift and
the signed trace error. -/
theorem shifted_atom_pair (B : Box) (H : SecondStart.Hecke) (m n : Divisor B.Place)
    {s : ℕ} (hs : LocalIndex B.P s) :
    mean B.J.F (fun i => eigen B.J.F i s *
      (B.monomial m i * B.monomial n i) * (central B.J i)^2) =
      4 * cq B.J.D * alpha B.J.D s * tau s *
        Squarefree.kernel B.p (Cq B.J - log s/2) m n +
      alpha B.J.D (ix B m) * alpha B.J.D (ix B n) *
        (∑ b ∈ (Nat.gcd (ix B m) (ix B n)).divisors,
          squareError B.J (s*(ix B m/b*(ix B n/b)))) := by
  have hm := local_index_coprime B m hs.2
  have hn := local_index_coprime B n hs.2
  rw [← shifted_square_kernel B m n hs.1 hm hn, ← mul_add,
    ← shifted_hecke_entry B.J H hs.1 (ix_pos B m) (ix_pos B n) hm hn,mean,mean,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [monomial_eq B m H i,monomial_eq B n H i]
  ring


def shiftedMoment (B : Box) (s : ℕ) :=
  ∑ m, ∑ n, sharp B.p B.X m * sharp B.p B.X n *
    mean B.J.F (fun i => eigen B.J.F i s *
      (B.monomial m i * B.monomial n i) * (central B.J i)^2)

theorem tested_second_expand (B : Box) (r : ℕ) (S : Finset ℕ) (γ : ℕ → ℝ)
    (ht : ∀ i, eigen B.J.F i r * test B.J B.P i ^ 2 =
      ∑ s ∈ S, γ s * eigen B.J.F i s) :
    mean B.J.F (fun i => eigen B.J.F i r * (B.value i)^2) =
      (∑ s ∈ S, γ s * shiftedMoment B s) / (4*B.normalizer^2) := by
  have he (i) : eigen B.J.F i r * (B.value i)^2 =
      ((∑ s ∈ S, γ s * eigen B.J.F i s) *
      mix (sharp B.p B.X) B.monomial i ^ 2 * (central B.J i)^2) / (4*B.normalizer^2) := by
    rw [← ht,Box.value,Box.moll,central]
    ring
  unfold shiftedMoment mean
  simp_rw [he,← mul_div_assoc]
  rw [← sum_div]
  refine congrArg (fun x : ℝ => x / (4*B.normalizer^2)) ?_
  simp_rw [mix,sq,sum_mul,mul_sum,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def shiftedCorrection (B : Box) (s : ℕ) :=
  ∑ m, ∑ n, sharp B.p B.X m * sharp B.p B.X n *
    (alpha B.J.D (ix B m) * alpha B.J.D (ix B n) *
      (∑ b ∈ (Nat.gcd (ix B m) (ix B n)).divisors,
        squareError B.J (s*(ix B m/b*(ix B n/b)))))

theorem shifted_moment_eq (B : Box) (H : SecondStart.Hecke)
    {s : ℕ} (hs : LocalIndex B.P s) :
    shiftedMoment B s = 4 * cq B.J.D * alpha B.J.D s * tau s *
      ((Cq B.J - log s/2)*B.normalizer + logTerm B.p B.X) + shiftedCorrection B s := by
  unfold shiftedMoment
  simp_rw [fun m n => shifted_atom_pair B H m n hs,mul_add,sum_add_distrib]
  rw [sharp_kernel_eval,mul_add]
  rfl

theorem shifted_moment_sum (B : Box) (H : SecondStart.Hecke) (S : Finset ℕ)
    (γ : ℕ → ℝ) (hs : ∀ s ∈ S, LocalIndex B.P s) :
    (∑ s ∈ S, γ s * shiftedMoment B s) =
      (4 * cq B.J.D * (∑ s ∈ S, γ s * alpha B.J.D s * tau s) *
        (Cq B.J * B.normalizer + logTerm B.p B.X) -
      4 * cq B.J.D * (∑ s ∈ S, γ s * alpha B.J.D s * tau s * (log s/2)) * B.normalizer)
        + ∑ s ∈ S, γ s * shiftedCorrection B s := by
  simp only [mul_sum,sum_mul]
  rw [← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun s h => ?_
  rw [shifted_moment_eq B H (hs s h)]
  ring


/-- A finite Hecke expansion of the inserted local test determines the
main term and its exact logarithmic correction. The signed trace error
uses the same coefficients and the same upper bound for the index. -/
theorem tested_second_mean (J : Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a)
    (H : SecondStart.Hecke) (r : ℕ) (S : Finset ℕ) (γ : ℕ → ℝ) {L : ℝ}
    (hs : ∀ s ∈ S, LocalIndex P s ∧ (s:ℝ) ≤ L)
    (ht : ∀ i, eigen J.F i r * test J P i ^ 2 = ∑ s ∈ S, γ s * eigen J.F i s) :
    let B := box J P a
    mean J.F (fun i => eigen J.F i r * (B.value i)^2) =
      cq J.D * (∑ s ∈ S, γ s * alpha J.D s * tau s) *
        (Cq J * B.normalizer + Squarefree.logTerm B.p B.X) / B.normalizer^2 -
      cq J.D * (∑ s ∈ S, γ s * alpha J.D s * tau s * (log s/2)) / B.normalizer +
      Cost.rawCorrection S γ (sharpSeq B) (sharpSeq B) J L a / (4*B.normalizer^2) := by
  intro B
  have hh := (B.normalizer_pos (valid J P ha)).ne'
  have he : (∑ s ∈ S, γ s * shiftedCorrection B s) =
      Cost.rawCorrection S γ (sharpSeq B) (sharpSeq B) J L a :=
    sharp_regroup_all J P ha S γ (fun s h => ⟨(hs s h).1.1,(hs s h).2⟩)
  change mean B.J.F (fun i => eigen B.J.F i r * (B.value i)^2) = _
  rw [tested_second_expand B r S γ ht,shifted_moment_sum B H S γ (fun s h => (hs s h).1),
    he,add_div]
  congr 1
  change (4 * cq J.D * (∑ s ∈ S, γ s * alpha J.D s * tau s) *
      (Cq J * B.normalizer + logTerm B.p B.X) -
      4 * cq J.D * (∑ s ∈ S, γ s * alpha J.D s * tau s * (log s/2)) * B.normalizer) /
      (4 * B.normalizer^2) = _
  field_simp
  ring

end QuadraticTwists.Arithmetic.Sieve
