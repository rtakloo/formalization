import QuadraticTwists.HarmonicBox
import QuadraticTwists.Conductor
import QuadraticTwists.SecondStart

/-!
# Hecke monomials on the squarefree support in §§10 and 12
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Finset Real

theorem eigen_one (F : Population) (i : Fin F.d) : eigen F i 1 = 1 := by
  simp [eigen,(F.normalized i).1]

theorem eigen_coprime (H : SecondStart.Hecke) (F : Population) (i : Fin F.d)
    {r n : ℕ} (hr : 0 < r) (hn : 0 < n) (hc : Nat.Coprime r n) :
    eigen F i (r*n) = eigen F i r * eigen F i n := by
  rw [H _ _ _ _ hr hn]
  symm
  rw [sum_eq_single_of_mem 1 (Nat.mem_divisors.mpr ⟨one_dvd _,hr.ne'⟩)]
  · simp
  intro b hb hne
  rw [if_neg]
  intro hdiv
  have he := Nat.dvd_gcd (Nat.mem_divisors.mp hb).1 hdiv
  rw [hc.gcd_eq_one] at he
  exact hne (Nat.eq_one_of_dvd_one he)

def chosen (B : Box) (m : Squarefree.Divisor B.Place) :=
  (univ : Finset B.Place).filter (fun j => m j = true)

theorem chosen_ix (B : Box) (m : Squarefree.Divisor B.Place) :
    HarmonicBox.ix B m = ∏ j ∈ chosen B m, j.val := by
  unfold HarmonicBox.ix HarmonicBox.encode chosen
  rw [prod_filter]
  apply prod_congr rfl
  intro j _
  cases h : m j <;> simp [h]


theorem ix_coprime (B : Box) (m : Squarefree.Divisor B.Place) (p : ℕ)
    (hp : p ∈ B.P) (hp' : Nat.Prime p) : ¬p ∣ HarmonicBox.ix B m := by
  rw [← hp'.coprime_iff_not_dvd,chosen_ix]
  apply Nat.Coprime.prod_right
  intro i _
  apply (Nat.coprime_primes hp' (HarmonicBox.in_support B _ i.property)).mpr
  intro e
  exact (mem_sdiff.mp i.property).2 (mem_union_left _ (e ▸ hp))

theorem conductor_coprime (B : Box) (m : Squarefree.Divisor B.Place) :
    (HarmonicBox.ix B m).Coprime B.J.D.q := by
  rw [chosen_ix]
  apply Nat.Coprime.prod_left
  intro i _
  have hi := HarmonicBox.in_support B _ i.property
  apply hi.coprime_iff_not_dvd.mpr
  intro hd
  apply (mem_sdiff.mp i.property).2
  rw [forbidden_eq]
  exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hi,hd,B.J.D.positive.ne'⟩)

theorem alpha_square (B : Box) (m : Squarefree.Divisor B.Place) :
    alpha B.J.D (HarmonicBox.ix B m) ^ 2 = 1 / (HarmonicBox.ix B m : ℝ) := by
  rw [SecondStart.square_character,if_pos ((ZMod.isUnit_iff_coprime _ _).mpr
    (conductor_coprime B m))]

theorem alpha_one (D : Twist) : alpha D 1 = 1 := by
  simp [alpha,Twist.value]

theorem partial_monomial (B : Box) (H : SecondStart.Hecke) (i : Fin B.J.F.d)
    (s : Finset B.Place) :
    ∏ j ∈ s, (alpha B.J.D j.val * eigen B.J.F i j.val) =
      alpha B.J.D (∏ j ∈ s, j.val) * eigen B.J.F i (∏ j ∈ s, j.val) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [alpha_one,eigen_one]
  | @insert j s hj ih =>
    have h0 : 0 < ∏ k ∈ s, k.val :=
      prod_pos (fun k _ => (HarmonicBox.in_support B _ k.property).pos)
    have h := HarmonicBox.in_support B _ j.property
    have hc : j.val.Coprime (∏ k ∈ s, k.val) := by
      apply Nat.Coprime.prod_right
      intro k hk
      apply (Nat.coprime_primes h (HarmonicBox.in_support B _ k.property)).mpr
      intro e
      exact hj ((Subtype.ext e : j = k).symm ▸ hk)
    rw [prod_insert hj,prod_insert hj,ih,SecondStart.alpha_mul,eigen_coprime H _ _ h.pos h0 hc]
    ring

theorem monomial_eq (B : Box) (m : Squarefree.Divisor B.Place)
    (H : SecondStart.Hecke) (i : Fin B.J.F.d) :
    B.monomial m i = alpha B.J.D (HarmonicBox.ix B m) * eigen B.J.F i (HarmonicBox.ix B m) := by
  rw [chosen_ix,← partial_monomial B H i,chosen,prod_filter]
  rfl



theorem local_index_coprime (B : Box) (m : Squarefree.Divisor B.Place)
    {s : ℕ} (hs : ∀ p : ℕ, Nat.Prime p → p ∣ s → p ∈ B.P) :
    Nat.Coprime s (HarmonicBox.ix B m) := by
  apply Nat.coprime_of_dvd
  exact fun p hp hd => ix_coprime B m p (hs p hp hd) hp

theorem insert_local_monomial (B : Box) (m : Squarefree.Divisor B.Place)
    (H : SecondStart.Hecke) (i : Fin B.J.F.d)
    {s : ℕ} (hs0 : 0 < s) (hs : ∀ p : ℕ, Nat.Prime p → p ∣ s → p ∈ B.P) :
    eigen B.J.F i s * B.monomial m i =
    alpha B.J.D (HarmonicBox.ix B m) * eigen B.J.F i (s*HarmonicBox.ix B m) := by
  rw [monomial_eq B m H i,eigen_coprime H B.J.F i hs0 (HarmonicBox.ix_pos B m)
    (local_index_coprime B m hs)]
  ring

open TraceError

/-- An exact first-moment error identity. The local correction remains
inside the arithmetic average, so the same formula includes P empty. -/
theorem mono_discrepancy (B : Box) (m : Squarefree.Divisor B.Place)
    (H : SecondStart.Hecke) :
    mean B.J.F (B.atom m) - 2/Squarefree.index B.p m =
      alpha B.J.D (HarmonicBox.ix B m) *
      (mean B.J.F (fun i => test B.J B.P i * eigen B.J.F i (HarmonicBox.ix B m) *
        central B.J i) - 2 * alpha B.J.D (HarmonicBox.ix B m)) := by
  have hd : mean B.J.F (B.atom m) =
      alpha B.J.D (HarmonicBox.ix B m) *
      mean B.J.F (fun i => test B.J B.P i * eigen B.J.F i (HarmonicBox.ix B m) *
        central B.J i) := by
    unfold mean
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    dsimp only [Box.atom,central]
    rw [monomial_eq B m H i]
    ring
  rw [hd,← HarmonicBox.ix_cast B m]
  rw [show (2:ℝ)/(HarmonicBox.ix B m:ℝ) = 2*(1/(HarmonicBox.ix B m:ℝ)) by ring,
      ← alpha_square B m]
  ring

end QuadraticTwists.Arithmetic.Sieve

