import HilbertWTError

/-! §28. At fixed m write a=d u, b=d v with u v=m.
The harmonic d-sum is taken separately for every ordered factorization. -/
namespace QuadraticTwists.Hilbert.Hecke
open Real Finset NumberField
variable {F : Type} [Field F] [NumberField F]
local notation "I" => Ideal (𝓞 F)
local notation "N" => Ideal.absNorm

theorem hecke_denominator (d u v m : I) (he : u*v = m) :
    √(N (d*u):ℝ) * √(N (d*v):ℝ) = (N d:ℝ) * √(N m:ℝ) := by
  rw [← he,map_mul,map_mul,map_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    sqrt_mul (by positivity),sqrt_mul (by positivity),sqrt_mul (by positivity)]
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (by positivity)]

theorem tt_error (s : Finset I) (pairs : I → Finset (I × I))
    (ds : I → I × I → Finset I) (x E : I → ℝ) {D T H Q : ℝ}
    (hd : 0 ≤ D) (ht : 0 ≤ T) (hh : 0 ≤ H)
    (hp : ∀ m ∈ s, ((pairs m).card:ℝ) ≤ T)
    (hm : ∀ m ∈ s, ∀ p ∈ pairs m, p.1*p.2 = m)
    (hs : ∀ m ∈ s, ∀ p ∈ pairs m, (∑ d ∈ ds m p, 1/(N d:ℝ)) ≤ H)
    (hx : ∀ m ∈ s, ∀ p ∈ pairs m, ∀ d ∈ ds m p,
      |x (d*p.1)| ≤ D ∧ |x (d*p.2)| ≤ D)
    (hq : (∑ m ∈ s, |E m|/√(N m:ℝ)) ≤ Q) :
    |∑ m ∈ s, ∑ p ∈ pairs m, ∑ d ∈ ds m p,
      x (d*p.1) * x (d*p.2) / (√(N (d*p.1):ℝ) * √(N (d*p.2):ℝ)) * E m| ≤
      T * (H * (D^2 * Q)) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hq (sq_nonneg D)) hh) ht)
  simp only [mul_sum]
  refine sum_le_sum fun m h => (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hp m h) (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p h' => (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hs m h p h') (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun d hd' => ?_
  obtain ⟨h1,h2⟩ := hx m h p h' d hd'
  rw [hecke_denominator d _ _ m (hm m h p h'),abs_mul,abs_div,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (N d:ℝ)*√(N m:ℝ))]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul h1 h2 (abs_nonneg _) hd) (by positivity)) (abs_nonneg _)).trans_eq ?_
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end QuadraticTwists.Hilbert.Hecke
