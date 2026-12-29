import HilbertPrimeModel
import QuadraticTwists.TiltWeight

/-! §28. The large-prime range costs twice its reciprocal mass beyond
the baseline exponent three. Here R = log log K. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Primes
open Finset Real QuadraticTwists.Typical
variable {P : Type*} [DecidableEq P] {n : ℕ} (M : Model P n)

theorem mass_split {s r : Finset P} (hrs : r ⊆ s) :
    mass M (s \ r) + mass M r = mass M s := sum_sdiff hrs

theorem tilt_bound {s r : Finset P} (hrs : r ⊆ s)
    (z : P → ℂ) (hz : ∀ j ∈ s, ‖z j‖ = 1) {R A : ℝ} {J : ℕ}
    (hr : 1 ≤ R) (ha : 0 ≤ A) (hj : 2*R ≤ J)
    (hs : mass M s ≤ R+A) (hu : mass M (s \ r) ≤ 4*log R+A)
    (he : remainder M s ≤ A) :
    M.μ.avg (fun i => (amp J (short M r i))^2 * square M s z i) ≤
      (2*exp (12*A)) * exp (3*R) * R^8 := by
  have hd : 0 < J := by exact_mod_cast (show 0 < (J:ℝ) by linarith)
  have pos := tilted M hrs z hz (show |(2:ℝ)| ≤ 2 by norm_num)
  have neg := tilted M hrs z hz (show |(-2:ℝ)| ≤ 2 by norm_num)
  rw [show peak 2 = 3 by norm_num [peak]] at pos
  rw [show peak (-2) = 11 by norm_num [peak]] at neg
  have hsplit := mass_split M hrs
  have hnn : 0 ≤ mass M (s \ r) := sum_nonneg fun j _ =>
    one_div_nonneg.mpr (by linarith [M.size j])
  have hsquare (i) : 0 ≤ square M s z i := prod_nonneg fun _ _ => sq_nonneg _
  refine (tilted_average M.μ (square M s z) (short M r) hsquare hd).trans ?_
  refine (add_le_add pos (mul_le_mul_of_nonneg_left neg (exp_pos _).le)).trans ?_
  have eq : (2*exp (12*A)) * exp (3*R) * R^8 =
      2*exp (12*A + 3*R + 8*log R) := by
    rw [exp_add,exp_add,show (8:ℝ) = ↑(8:ℕ) by norm_num, exp_nat_mul,
      exp_log (by linarith : 0 < R)]
    ring
  rw [eq,two_mul,← exp_add]
  exact add_le_add (exp_le_exp.mpr (by linarith)) (exp_le_exp.mpr (by linarith [log_nonneg hr]))

/-- Direct substitution gives the powers in the two raw bounds. -/
theorem raw_scale {K : ℝ} (hk : 1 < K) (hr : 1 ≤ log (log K)) :
    exp (3 * log (log K)) * log (log K)^8 =
      (√(log K))^6 * (√(log (log K)))^16 := by
  rw [show (3:ℝ) = ↑(3:ℕ) by norm_num, exp_nat_mul,exp_log (log_pos hk),
      show 6 = 2*3 by norm_num, show 16 = 2*8 by norm_num,
      pow_mul,pow_mul (√(log (log K))),sq_sqrt (log_pos hk).le,sq_sqrt (by linarith)]

end QuadraticTwists.Hilbert.Primes
