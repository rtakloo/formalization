import QuadraticTwists.TestedSecond
import QuadraticTwists.ProfileSquare
import QuadraticTwists.ProfileRegroup

/-! # The second moment of an arbitrary squarefree profile in §10 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Finset Real Squarefree TraceError HarmonicBox

def Box.profileValue (B : Box) (w : Divisor B.Place → ℝ) (i : Fin B.J.F.d) :=
  mix (Squarefree.coeff B.p w) B.atom i / (2*B.normalizer)

theorem Box.profileValue_eq (B : Box) (w : Divisor B.Place → ℝ) (i : Fin B.J.F.d) :
    B.profileValue w i = central B.J i *
      (test B.J B.P i * mix (Squarefree.coeff B.p w) B.monomial i / (2*B.normalizer)) := by
  rw [Box.profileValue,← mul_div_assoc]
  unfold mix Box.atom central
  simp only [mul_sum]
  exact congrArg (fun z : ℝ => z / (2*B.normalizer))
    (sum_congr rfl fun _ _ => by ring)

theorem Box.profileValue_sharp (B : Box) (i : Fin B.J.F.d) :
    B.profileValue (cut B.p B.X) i = B.value i := (B.raw i).symm

theorem Box.profileValue_sub (B : Box) (u v : Divisor B.Place → ℝ) (i : Fin B.J.F.d) :
    B.profileValue (fun d => u d - v d) i = B.profileValue u i - B.profileValue v i := by
  unfold profileValue mix Squarefree.coeff applyTo
  simp only [mul_sub,sum_sub_distrib,sub_mul,sub_div]

theorem profile_kernel_eval (B : Box) (w : Divisor B.Place → ℝ) (c C : ℝ) :
    (∑ m, ∑ n, Squarefree.coeff B.p w m * Squarefree.coeff B.p w n *
      (c * Squarefree.kernel B.p C m n)) =
      c * (C * energy B.p w - logEnergy B.p w) := by
  rw [← Squarefree.profile_quadratic B.p B.prime_gt w]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring


def profileMoment (B : Box) (w : Divisor B.Place → ℝ) (s : ℕ) :=
  ∑ m, ∑ n, Squarefree.coeff B.p w m * Squarefree.coeff B.p w n *
    mean B.J.F (fun i => eigen B.J.F i s *
      (B.monomial m i * B.monomial n i) * (central B.J i)^2)

theorem profile_second_expand (B : Box) (w : Divisor B.Place → ℝ)
    (f : Fin B.J.F.d → ℝ) (S : Finset ℕ) (γ : ℕ → ℝ)
    (ht : ∀ i, f i * test B.J B.P i ^ 2 = ∑ s ∈ S, γ s * eigen B.J.F i s) :
    mean B.J.F (fun i => f i * (B.profileValue w i)^2) =
      (∑ s ∈ S, γ s * profileMoment B w s) / (4*B.normalizer^2) := by
  have he (i) : f i * (B.profileValue w i)^2 =
      ((∑ s ∈ S, γ s * eigen B.J.F i s) *
      mix (Squarefree.coeff B.p w) B.monomial i ^ 2 * (central B.J i)^2) /
        (4*B.normalizer^2) := by
    rw [← ht,Box.profileValue_eq]
    ring
  unfold profileMoment mean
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

def profileCorrection (B : Box) (w : Divisor B.Place → ℝ) (s : ℕ) :=
  ∑ m, ∑ n, Squarefree.coeff B.p w m * Squarefree.coeff B.p w n *
    (alpha B.J.D (ix B m) * alpha B.J.D (ix B n) *
      (∑ b ∈ (Nat.gcd (ix B m) (ix B n)).divisors,
        squareError B.J (s*(ix B m/b*(ix B n/b)))))

theorem profile_moment_eq (B : Box) (w : Divisor B.Place → ℝ) (H : SecondStart.Hecke)
    {s : ℕ} (hs : LocalIndex B.P s) :
    profileMoment B w s = 4 * cq B.J.D * alpha B.J.D s * tau s *
      ((Cq B.J - log s/2) * energy B.p w - logEnergy B.p w) +
      profileCorrection B w s := by
  unfold profileMoment
  simp_rw [fun m n => shifted_atom_pair B H m n hs,mul_add,sum_add_distrib]
  rw [profile_kernel_eval]
  rfl

theorem profile_moment_sum (B : Box) (w : Divisor B.Place → ℝ) (H : SecondStart.Hecke)
    (S : Finset ℕ) (γ : ℕ → ℝ) (hs : ∀ s ∈ S, LocalIndex B.P s) :
    (∑ s ∈ S, γ s * profileMoment B w s) =
      (4 * cq B.J.D * (∑ s ∈ S, γ s * alpha B.J.D s * tau s) *
        (Cq B.J * energy B.p w - logEnergy B.p w) -
      4 * cq B.J.D * (∑ s ∈ S, γ s * alpha B.J.D s * tau s * (log s/2)) * energy B.p w)
        + ∑ s ∈ S, γ s * profileCorrection B w s := by
  simp only [mul_sum,sum_mul]
  rw [← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun s h => ?_
  rw [profile_moment_eq B w H (hs s h)]
  ring


/-- The test can be any function whose product with the local factor
squared has the indicated finite Hecke expansion. -/
theorem profile_second_tested (J : Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a)
    (w : Divisor (box J P a).Place → ℝ) (hw : onBox (box J P a) w)
    (H : SecondStart.Hecke) (f : Fin J.F.d → ℝ) (S : Finset ℕ) (γ : ℕ → ℝ) {L : ℝ}
    (hs : ∀ s ∈ S, LocalIndex P s ∧ (s:ℝ) ≤ L)
    (ht : ∀ i, f i * test J P i ^ 2 = ∑ s ∈ S, γ s * eigen J.F i s) :
    let B := box J P a
    mean J.F (fun i => f i * (B.profileValue w i)^2) =
      cq J.D * (∑ s ∈ S, γ s * alpha J.D s * tau s) *
        (Cq J * energy B.p w - logEnergy B.p w) / B.normalizer^2 -
      cq J.D * (∑ s ∈ S, γ s * alpha J.D s * tau s * (log s/2)) *
        energy B.p w / B.normalizer^2 +
      Cost.rawCorrection S γ (profileSeq B w) (profileSeq B w) J L a / (4*B.normalizer^2) := by
  intro B
  have he : (∑ s ∈ S, γ s * profileCorrection B w s) =
      Cost.rawCorrection S γ (profileSeq B w) (profileSeq B w) J L a :=
    profile_regroup_all J P ha w hw S γ (fun s h => ⟨(hs s h).1.1,(hs s h).2⟩)
  change mean B.J.F (fun i => f i * (B.profileValue w i)^2) = _
  rw [profile_second_expand B w f S γ ht,profile_moment_sum B w H S γ (fun s h => (hs s h).1),
    he,add_div]
  congr 1
  change (4 * cq J.D * (∑ s ∈ S, γ s * alpha J.D s * tau s) *
      (Cq J * energy B.p w - logEnergy B.p w) -
      4 * cq J.D * (∑ s ∈ S, γ s * alpha J.D s * tau s * (log s/2)) * energy B.p w) /
      (4 * B.normalizer^2) = _
  ring

/-- The untested second moment with the sharp normalizer retained
for all profiles. -/
theorem profile_second_mean (J : Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a)
    (w : Divisor (box J P a).Place → ℝ) (hw : onBox (box J P a) w)
    (H : SecondStart.Hecke) (S : Finset ℕ) (γ : ℕ → ℝ) {L : ℝ}
    (hs : ∀ s ∈ S, LocalIndex P s ∧ (s:ℝ) ≤ L)
    (ht : ∀ i, test J P i ^ 2 = ∑ s ∈ S, γ s * eigen J.F i s) :
    let B := box J P a
    mean J.F (fun i => (B.profileValue w i)^2) =
      cq J.D * (∑ s ∈ S, γ s * alpha J.D s * tau s) *
        (Cq J * energy B.p w - logEnergy B.p w) / B.normalizer^2 -
      cq J.D * (∑ s ∈ S, γ s * alpha J.D s * tau s * (log s/2)) *
        energy B.p w / B.normalizer^2 +
      Cost.rawCorrection S γ (profileSeq B w) (profileSeq B w) J L a / (4*B.normalizer^2) := by
  simpa only [one_mul] using profile_second_tested J P ha w hw H (fun _ => 1) S γ hs
    (fun i => (one_mul _).trans (ht i))

end QuadraticTwists.Arithmetic.Sieve
