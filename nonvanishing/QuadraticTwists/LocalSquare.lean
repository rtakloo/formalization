import QuadraticTwists.SharpSecond

/-! # Squared local test factors in the second harmonic moment

Apply the prime Hecke operator twice, retaining the downward step when the
index is divisible by the prime. This handles all indices and also primes of
the conductor.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open TraceError Finset

def act (D : Twist) (p : ℕ) (f : ℕ → ℝ) (n : ℕ) :=
  (1 + alpha D p ^ 2) * f n - alpha D p * (f (p*n) + if p ∣ n then f (n/p) else 0)

def actTwice (D : Twist) (p : ℕ) (f : ℕ → ℝ) := act D p (act D p f)

theorem factor_insert (J : Instance) {P : Finset ℕ} {p : ℕ} (hn : p ∉ P)
    (hp : Nat.Prime p) :
    factor J (insert p P) = factor J P * (1 - alpha J.D p ^ 2) := by
  rw [factor,factor,forbidden_eq,forbidden_eq,insert_union,SecondStart.square_character]
  simp only [ZMod.isUnit_iff_coprime,hp.coprime_iff_not_dvd]
  by_cases hd : p ∣ J.D.q
  · have hi : p ∈ P ∪ J.D.q.primeFactors :=
      mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp,hd,J.D.positive.ne'⟩)
    rw [insert_eq_of_mem hi,if_neg (not_not.mpr hd),sub_zero,mul_one]
  · have hi : p ∉ P ∪ J.D.q.primeFactors := by
      intro h
      exact (mem_union.mp h).elim hn (fun h' => hd (Nat.mem_primeFactors.mp h').2.1)
    rw [prod_insert hi,if_pos hd,mul_comm]

/-- The action on a Hecke eigenfunction includes the second branch of
the Hecke relation at every multiple of the test prime. -/
theorem act_eigen (D : Twist) (H : SecondStart.Hecke) (F : Population) (i : Fin F.d)
    {p n : ℕ} (hp : Nat.Prime p) (hn : 0 < n) :
    act D p (eigen F i) n = eigen F i n * (1 - alpha D p * eigen F i p + alpha D p ^ 2) := by
  have h : eigen F i p * eigen F i n =
      eigen F i (p*n) + if p ∣ n then eigen F i (n/p) else 0 := by
    rw [H _ _ _ _ hp.pos hn,hp.divisors,sum_insert (by simp [hp.ne_one.symm])]
    simp [Nat.div_self hp.pos]
  rw [act,← h]
  ring

theorem actTwice_eigen (D : Twist) (H : SecondStart.Hecke) (F : Population) (i : Fin F.d)
    {p n : ℕ} (hp : Nat.Prime p) (hn : 0 < n) :
    actTwice D p (eigen F i) n = eigen F i n * (1 - alpha D p * eigen F i p + alpha D p ^ 2)^2 := by
  rw [actTwice,act,act_eigen D H F i hp hn,act_eigen D H F i hp (Nat.mul_pos hp.pos hn)]
  have h := act_eigen D H F i hp hn
  rw [act] at h
  by_cases hd : p ∣ n
  · rw [if_pos hd,act_eigen D H F i hp (Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos)]
    rw [if_pos hd] at h
    linear_combination (1 - alpha D p * eigen F i p + alpha D p ^ 2) * h
  · rw [if_neg hd]
    rw [if_neg hd] at h
    linear_combination (1 - alpha D p * eigen F i p + alpha D p ^ 2) * h

theorem act_main_pow (D : Twist) {p r : ℕ} (hp : Nat.Prime p)
    (hc : p.Coprime r) (k : ℕ) :
    act D p (fun n => alpha D n * tau n) (p^k*r) =
      (1-alpha D p^2) * (alpha D (p^k*r) * tau r) := by
  have ht := SharpDiagonal.tau_prime_power_mul hp hc
  have hi (j : ℕ) : p * (p^j*r) = p^(j+1)*r := by rw [pow_succ',mul_assoc]
  cases k with
  | zero =>
    have hd := hp.coprime_iff_not_dvd.mp hc
    have hf := ht 1
    norm_num at hf
    rw [pow_zero,one_mul,act,if_neg hd]
    rw [SecondStart.alpha_mul D p r,hf]
    ring
  | succ k =>
    have hd : p ∣ p^(k+1)*r := by rw [← hi]; exact dvd_mul_right _ _
    rw [act,if_pos hd]
    rw [hi (k+1),← hi k,Nat.mul_div_cancel_left _ hp.pos,hi k,ht (k+2),ht (k+1),ht k,
      ← hi (k+1),SecondStart.alpha_mul D p _,← hi k,SecondStart.alpha_mul D p _]
    push_cast
    ring

/-- Two local factors remove every index divisible by p. At a prime
of the conductor these indices already have character value zero. -/
theorem actTwice_main (D : Twist) {p n : ℕ} (hp : Nat.Prime p) (hn : 0 < n) :
    actTwice D p (fun r => alpha D r * tau r) n =
      if p ∣ n then 0 else (1-alpha D p^2) * (alpha D n * tau n) := by
  obtain ⟨k,r,hd,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have ha := act_main_pow D hp (hp.coprime_iff_not_dvd.mpr hd)
  have hi (j : ℕ) : p * (p^j*r) = p^(j+1)*r := by rw [pow_succ',mul_assoc]
  rw [actTwice,act,ha k,hi k,ha (k+1),← hi k,SecondStart.alpha_mul D p (p^k*r)]
  cases k with
  | zero =>
    rw [pow_zero,one_mul,if_neg hd,if_neg hd]
    ring
  | succ k =>
    rw [← hi k,if_pos (dvd_mul_right _ _),if_pos (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ hp.pos,ha k,SecondStart.alpha_mul D p (p^k*r)]
    ring

end QuadraticTwists.Arithmetic.Sieve
