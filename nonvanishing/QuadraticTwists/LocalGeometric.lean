import QuadraticTwists.ObservableBound
import QuadraticTwists.ModelBase

/-! # A uniform series for the local density in §11

The quadratic invariant of the Chebyshev recursion controls the
endpoints as well as the interior. The even subsequence has its own
second-order recursion, which we sum absolutely.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Transfer
open Finset Sieve Typical

def localTerm (F : Population) (i : Fin F.d) (p j : ℕ) :=
  eigen F i (p^(2*j)) / (p:ℝ)^j

def primeW (F : Population) (i : Fin F.d) (p : ℕ) :=
  (1+1/(p:ℝ)) / ((1+1/(p:ℝ))^2 - eigen F i p ^ 2 / p)

theorem cheb_rec (x : ℝ) (k : ℕ) : U (k+2) x = x * U (k+1) x - U k x := by
  rw [U]

theorem cheb_invariant (x : ℝ) (k : ℕ) :
    U (k+1) x ^ 2 + U k x ^ 2 - x * U (k+1) x * U k x = 1 := by
  induction k with
  | zero => simp [U]; ring
  | succ k ih => rw [cheb_rec x k]; linear_combination ih

theorem cheb_bound {x : ℝ} (hx : |x| ≤ 2) (k : ℕ) :
    |U k x| ≤ (k:ℝ)+1 := by
  induction k with
  | zero => simp [U]
  | succ k ih =>
    have hm : x * U (k+1) x * U k x ≤ 2 * |U (k+1) x| * |U k x| := by
      apply (le_abs_self _).trans
      rw [abs_mul,abs_mul]
      gcongr
    have h : (|U (k+1) x| - |U k x|)^2 ≤ 1 := by
      rw [sub_sq,sq_abs,sq_abs]
      linarith only [hm,cheb_invariant x k]
    have h' : |U (k+1) x| - |U k x| ≤ 1 := by
      nlinarith [sq_nonneg (|U (k+1) x| - |U k x| - 1)]
    push_cast
    linarith

theorem eigen_prime_power (H : SecondStart.Hecke) {p : ℕ} (hp : Nat.Prime p)
    (F : Population) (i : Fin F.d) (k : ℕ) :
    eigen F i (p^k) = U k (eigen F i p) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [U,eigen_one]
  | one => simp [U]
  | more k ih ih' =>
    have h : eigen F i p * eigen F i (p^(k+1)) =
        eigen F i (p*(p^(k+1))) + eigen F i (p^k) := by
      rw [H _ _ _ _ hp.pos (pow_pos hp.pos _),hp.divisors,
        sum_insert (by simp [hp.ne_one.symm])]
      simp [Nat.div_self hp.pos,pow_succ' p k,Nat.mul_div_cancel_left _ hp.pos]
    rw [pow_succ' p (k+1),cheb_rec,← ih,← ih']
    linarith only [h]

theorem local_term_bound (H : SecondStart.Hecke) (D : Ramanujan) {p : ℕ}
    (hp : Nat.Prime p) (F : Population) (i : Fin F.d) (j : ℕ) :
    |localTerm F i p j| ≤ (2*(j:ℝ)+1)/(p:ℝ)^j := by
  rw [localTerm,eigen_prime_power H hp,abs_div,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)^j)]
  exact div_le_div_of_nonneg_right (by simpa using cheb_bound (D F i p hp) (2*j)) (by positivity)


theorem local_majorant {p : ℕ} (hp : Nat.Prime p) :
    Summable (fun j : ℕ => (2*(j:ℝ)+1)/(p:ℝ)^j) := by
  have ht : ‖(p:ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have h₁ := (summable_pow_mul_geometric_of_norm_lt_one 1 ht).mul_left (2:ℝ)
  have h₂ := summable_geometric_of_norm_lt_one ht
  simpa only [pow_one,inv_pow,div_eq_mul_inv,add_mul,one_mul,mul_assoc] using h₁.add h₂

theorem primeW_denom (D : Ramanujan) {p : ℕ} (hp : Nat.Prime p)
    (F : Population) (i : Fin F.d) :
    0 < (1+1/(p:ℝ))^2 - eigen F i p ^ 2 / p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have he := pow_le_pow_left₀ (abs_nonneg _) (D F i p hp) 2
  rw [sq_abs] at he
  have ht : 0 < 1-1/(p:ℝ) := sub_pos.mpr ((div_lt_one (by positivity)).mpr h)
  calc
    0 < (1-1/(p:ℝ))^2 := by positivity
    _ = (1+1/(p:ℝ))^2 - 2^2 / (p:ℝ) := by ring
    _ ≤ _ := sub_le_sub_left (div_le_div_of_nonneg_right he (by positivity)) _

theorem primeW_pos (D : Ramanujan) {p : ℕ} (hp : Nat.Prime p)
    (F : Population) (i : Fin F.d) : 0 < primeW F i p :=
  div_pos (by positivity) (primeW_denom D hp F i)

theorem cheb_even (x : ℝ) (k : ℕ) :
    U (k+4) x = (x^2-2)*U (k+2) x - U k x := by
  rw [cheb_rec x (k+2),cheb_rec x (k+1)]
  linear_combination cheb_rec x k

theorem local_recurrence (H : SecondStart.Hecke) {p : ℕ} (hp : Nat.Prime p)
    (F : Population) (i : Fin F.d) (k : ℕ) :
    localTerm F i p (k+2) =
      ((eigen F i p ^ 2-2)/p) * localTerm F i p (k+1) -
      (1/(p:ℝ))^2 * localTerm F i p k := by
  simp only [localTerm,eigen_prime_power H hp]
  simp only [mul_add,pow_add]
  rw [show 2*2 = (4:ℕ) by decide,show 2*1 = (2:ℕ) by decide,cheb_even]
  simp only [div_eq_mul_inv,mul_inv,← inv_pow]
  ring

/-- The even generating series in Lemma 11.1, including ramified
twist primes since this local density is independent of the twist. -/
theorem local_series (H : SecondStart.Hecke) (D : Ramanujan) {p : ℕ}
    (hp : Nat.Prime p) (F : Population) (i : Fin F.d) :
    HasSum (localTerm F i p) (primeW F i p) := by
  have h : Summable (localTerm F i p) :=
    Summable.of_norm_bounded _ (local_majorant hp) fun j =>
      (Real.norm_eq_abs _).trans_le (local_term_bound H D hp F i j)
  let f := localTerm F i p
  let L := ∑' n, f n
  have hs : HasSum f L := h.hasSum
  have h₁ := (hasSum_nat_add_iff' 1).mpr hs
  have h₂ := (hasSum_nat_add_iff' 2).mpr hs
  have h₃ := (h₁.mul_left ((eigen F i p ^ 2 - 2)/p)).sub
      (hs.mul_left ((1/(p:ℝ))^2))
  have hrec : (fun k => f (k+2)) = fun k =>
      ((eigen F i p ^ 2 - 2)/p) * f (k+1) - (1/(p:ℝ))^2 * f k :=
    funext (local_recurrence H hp F i)
  rw [hrec] at h₂
  have h₄ := h₂.unique h₃
  have hf : f 0 = 1 := by simp [f,localTerm,eigen_one]
  have hf' : f 1 = (eigen F i p ^ 2 - 1) / (p:ℝ) := by
    rw [show f = localTerm F i p from rfl,localTerm,eigen_prime_power H hp]
    simp [U,pow_two]
  rw [Finset.sum_range_succ,Finset.sum_range_one,hf,hf'] at h₄
  have he : L = primeW F i p := by
    rw [primeW,eq_div_iff (primeW_denom D hp F i).ne']
    linear_combination h₄
  exact he ▸ hs

end QuadraticTwists.Arithmetic.Transfer
