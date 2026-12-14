import QuadraticTwists.ConductorShape
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Divisors

/-! # The odd and dyadic conductor factors in §7 -/
namespace QuadraticTwists.Scaled

/-- Extract the entire dyadic part of each factor. Odd prime squares
are excluded even when the prime divides both factors. -/
theorem conductor_split (D : Arithmetic.Twist) {g : ℕ} (hg : g ∈ D.q.divisors) :
    ∃ α β m n : ℕ, g = 2^α*m ∧ D.q/g = 2^β*n ∧ 2^(α+β) ≤ 8 ∧
      0 < m ∧ 0 < n ∧ Nat.Coprime 2 m ∧ Nat.Coprime 2 n ∧ m.Coprime n ∧ Squarefree m := by
  have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)
  have hq : 0 < g * (D.q/g) := by rw [he]; exact D.positive
  obtain ⟨α,m,hm,hgm⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.pos_of_mem_divisors hg).ne'
  obtain ⟨β,n,hn,hqn⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.pos_of_mul_pos_left hq).ne'
  have heq : D.q = 2^(α+β)*(m*n) := by
    calc
      D.q = g * (D.q/g) := he.symm
      _ = _ := by rw [hqn,hgm,pow_add]; ring
  have hb : α+β ≤ 3 := by
    by_contra! h
    apply no_sixteen D
    rw [heq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 4 ≤ α+β from h)) _
  have hsq : Squarefree (m*n) := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    have ho : p ≠ 2 := by
      rintro rfl
      exact Nat.prime_two.coprime_iff_not_dvd.mp (hm.mul hn).coprime_two_left
        (dvd_of_mul_right_dvd hd)
    apply no_odd_square D hp ho
    rw [sq,heq]
    exact dvd_mul_of_dvd_right hd _
  have hc := Nat.coprime_of_squarefree_mul hsq
  exact ⟨α,β,m,n,hgm,hqn,Nat.pow_le_pow_right (by decide : 0 < 2) hb,hm.pos,hn.pos,
    hm.coprime_two_left,hn.coprime_two_left,hc,((Nat.squarefree_mul hc).mp hsq).1⟩

end QuadraticTwists.Scaled
