import QuadraticTwists.SimpleZeroInsertion
import QuadraticTwists.SimpleZeroTransfer
import QuadraticTwists.LocalExpansion

/-! §21.1. Exact mixed Hecke expansion for two independently chosen
mollifiers and derivatives, retaining the conductor-dependent denominator
and the entire signed residual. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve TraceError Filter Topology Finset Real Squarefree Typical HarmonicBox

def tracePair (I : Instance) (U V : Fin I.F.d → ℝ) (r : ℕ) :=
  mean I.F (fun i => eigen I.F i r * (U i * V i))

theorem pair_atom (B : Box) (H : SecondStart.Hecke) (m n : Divisor B.Place)
    (U V : Fin B.J.F.d → ℝ) {s : ℕ} (hs : LocalIndex B.P s) :
    mean B.J.F (fun i => eigen B.J.F i s *
      (B.monomial m i * B.monomial n i) * (U i * V i)) =
    alpha B.J.D (ix B m) * alpha B.J.D (ix B n) *
      (∑ b ∈ (Nat.gcd (ix B m) (ix B n)).divisors,
        tracePair B.J U V (s*(ix B m/b*(ix B n/b)))) := by
  have hm := ix_pos B m
  have hn := ix_pos B n
  have hc := local_index_coprime B m hs.2
  have hd := local_index_coprime B n hs.2
  have hv : ((ix B m).divisors.filter (fun b => b ∣ ix B n)) =
      (Nat.gcd (ix B m) (ix B n)).divisors := by
    ext b
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,hm.ne',
      (Nat.gcd_pos_of_pos_left _ hm).ne',ne_eq,not_false_eq_true,and_true]
  have he (i : Fin B.J.F.d) : eigen B.J.F i s * (eigen B.J.F i (ix B m) * eigen B.J.F i (ix B n)) =
      ∑ b ∈ (Nat.gcd (ix B m) (ix B n)).divisors, eigen B.J.F i (s*(ix B m/b*(ix B n/b))) := by
    rw [H _ i _ _ hm hn,← sum_filter,hv,mul_sum]
    refine sum_congr rfl fun b hb => ?_
    obtain ⟨_,_,hr,hc'⟩ := SharpDiagonal.reduced hm hn hc hd hb
    exact (eigen_coprime H B.J.F i hs.1 hr hc').symm
  unfold tracePair mean
  conv_rhs => rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [monomial_eq B m H,monomial_eq B n H,← mul_sum,← sum_mul,← he]
  ring

def pairTerm (B : Box) (w v : Divisor B.Place → ℝ) (s : ℕ) (E : ℕ → ℝ) :=
  ∑ m, ∑ n, Squarefree.coeff B.p w m * Squarefree.coeff B.p v n *
    (alpha B.J.D (ix B m) * alpha B.J.D (ix B n) *
      (∑ b ∈ (Nat.gcd (ix B m) (ix B n)).divisors,
        E (s*(ix B m/b*(ix B n/b)))))

def denom (I : Instance) (P : Finset ℕ) := 2*factor I P*T I

theorem mixed_expansion (I : Instance) (P : Finset ℕ) (a : ℝ) (H : SecondStart.Hecke)
    (U V : Fin I.F.d → ℝ) (w v : ℝ → ℝ)
    (r : ℕ) (S : Finset ℕ) (γ : ℕ → ℝ)
    (hS : ∀ s ∈ S, LocalIndex P s)
    (ht : ∀ i, eigen I.F i r * test I P i ^ 2 = ∑ s ∈ S, γ s * eigen I.F i s) :
    let B := boxAt I P a
    mean I.F (fun i => eigen I.F i r * ((U i * M I P a w i) * (V i * M I P a v i))) =
      pairError B (profileOf B w) (profileOf B v) S γ (tracePair I U V) / (denom I P)^2 := by
  intro B
  have he (i) : eigen I.F i r * ((U i * M I P a w i) * (V i * M I P a v i)) =
      ((∑ s ∈ S, γ s * eigen I.F i s) *
      (mix (Squarefree.coeff B.p (profileOf B w)) B.monomial i *
       mix (Squarefree.coeff B.p (profileOf B v)) B.monomial i) *
      (U i * V i)) / (denom I P)^2 := by
    rw [← ht]
    change eigen I.F i r * ((U i * (test I P i *
      mix (Squarefree.coeff B.p (profileOf B w)) B.monomial i / denom I P)) *
      (V i * (test I P i * mix (Squarefree.coeff B.p (profileOf B v)) B.monomial i /
        denom I P))) = _
    ring
  unfold mean pairError
  simp_rw [he,← mul_div_assoc]
  rw [← sum_div]
  refine congrArg (fun x : ℝ => x / (denom I P)^2) ?_
  simp_rw [mix,sum_mul,mul_sum,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  conv_rhs => rw [← mul_sum,← mul_sum,← mul_sum]
  erw [← pair_atom B H m n U V (hS s hs),mean]
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => by ring!

theorem pair_split (B : Box) (w v : Divisor B.Place → ℝ)
    (S : Finset ℕ) (γ E A : ℕ → ℝ) :
    pairError B w v S γ E =
      (∑ s ∈ S, γ s * pairTerm B w v s A) +
        pairError B w v S γ (fun r => E r - A r) := by
  simp only [pairError,pairTerm,sum_sub_distrib,mul_sub,add_sub_cancel]

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
