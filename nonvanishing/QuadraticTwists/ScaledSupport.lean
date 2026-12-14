import QuadraticTwists.SaddleSum

/-! # Support after cancelling the common divisor in the two Poisson congruences -/
namespace QuadraticTwists.Scaled
open Poisson SaddleSum Finset

/-- For either choice of periods the original two congruences give divisibility
by the reduced modulus even when it is not coprime to the cancelled divisor.
The second congruence also gives the primitivity needed for Möbius inversion. -/
theorem support {Q g C q : ℕ} {D E : Primitive} (i : Period Q D) (j : Period Q E)
    {v : ℕ} {a b : ℤ} (hg : 0 < g) (hc : 0 < C) (hQ : Q = g*q) (hf : C.Coprime q)
    (hp : coefficient i j v (g*C, (g:ℤ)*a, (g:ℤ)*b) ≠ 0) :
    (C:ℤ) ∣ (q:ℤ)^2*v-a*b ∧ b.natAbs.Coprime C := by
  letI : NeZero (g*C) := ⟨(Nat.mul_pos hg hc).ne'⟩
  rw [coefficient_eq] at hp
  change P (g*C) i j v ((g:ℤ)*a) ((g:ℤ)*b) ≠ 0 at hp
  obtain ⟨h,_,hh⟩ := exists_ne_zero_of_sum_ne_zero (div_ne_zero_iff.mp hp).1
  obtain ⟨⟨m,hm⟩,⟨n,hn⟩⟩ := congruences additive i j h hh
  simp only [hQ,Nat.cast_mul] at hm hn
  have hgz : (g:ℤ) ≠ 0 := by positivity
  have ha : (q:ℤ)*v*rep h+a = C*m := by
    apply mul_left_cancel₀ hgz
    linear_combination hm
  have hb : (q:ℤ)*rep h⁻¹+b = C*n := by
    apply mul_left_cancel₀ hgz
    linear_combination hn
  constructor
  · obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp (inverse h)
    rw [Nat.cast_mul] at hk
    refine ⟨(q:ℤ)^2*v*g*k + q*v*rep h*n - m*b,?_⟩
    linear_combination (q:ℤ)^2*v*hk + (q:ℤ)*v*rep h*hb - b*ha
  · have hi := coprime h⁻¹
    rw [Nat.cast_mul] at hi
    obtain ⟨s,t,hst⟩ := hf.symm.isCoprime.mul_left hi.of_mul_right_right
    have hu : IsCoprime b (C:ℤ) := by
      refine ⟨-s, s*n+t, ?_⟩
      linear_combination hst - s*hb
    simpa only [Int.gcd_eq_natAbs,Int.natAbs_natCast,Nat.coprime_iff_gcd_eq_one] using
      Int.isCoprime_iff_gcd_eq_one.mp hu

end QuadraticTwists.Scaled
