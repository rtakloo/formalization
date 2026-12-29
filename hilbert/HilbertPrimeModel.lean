import QuadraticTwists.TiltProduct
import QuadraticTwists.TiltMarkov

/-! §28. The independent comparison law may be a finite quadrature rule.
The index type labels prime ideals, never their norms. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Primes
open Finset Real
open QuadraticTwists.Typical

structure Model (P : Type*) (n : ℕ) where
  μ : Law n
  p : P → ℝ
  a : P → ℝ
  T : P → Fin n → ℝ
  size : ∀ j, 2 ≤ p j
  scale : ∀ j, a j ^ 2 = 1 / p j
  support : ∀ j i, |T j i| ≤ 2
  mean : ∀ j, μ.avg (T j) = 0
  var : ∀ j, μ.avg (fun i => T j i ^ 2) = 1
  independent : ∀ (s : Finset P) (f : P → ℝ → ℝ),
    μ.avg (fun i => ∏ j ∈ s, f j (T j i)) =
      ∏ j ∈ s, μ.avg (fun i => f j (T j i))

variable {P : Type*} {n : ℕ} (M : Model P n)

def short (s : Finset P) (i : Fin n) := ∑ j ∈ s, M.a j * M.T j i

theorem covariance {j k : P} (hne : j ≠ k) :
    M.μ.avg (fun i => M.T j i * M.T k i) = 0 := by
  classical
  simpa [hne,M.mean] using M.independent {j,k} (fun _ x => x)

theorem variance (s : Finset P) :
    M.μ.avg (fun i => short M s i ^ 2) = ∑ j ∈ s, 1/M.p j := by
  classical
  have he : M.μ.avg (fun i => short M s i ^ 2) =
      ∑ j ∈ s, ∑ k ∈ s, M.a j * M.a k * M.μ.avg (fun i => M.T j i * M.T k i) := by
    unfold short Law.avg
    simp only [sq,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_eq_single_of_mem j hj]
  · simp_rw [← sq,M.scale,M.var,mul_one]
  · intro k _ hne
    rw [covariance M hne.symm,mul_zero]

def square (s : Finset P) (z : P → ℂ) (i : Fin n) :=
  ∏ j ∈ s, localSquare (M.p j) (M.a j) (z j) (M.T j i)

theorem local_exp (j : P) {z : ℂ} (hz : ‖z‖ = 1) {h : ℝ} (hh : |h| ≤ 2) :
    M.μ.avg (fun i => exp (h*(M.a j*M.T j i)) *
      localSquare (M.p j) (M.a j) z (M.T j i)) ≤
      exp (peak h * (1/M.p j) + tiltConstant * (1/(M.p j)^(3/2:ℝ))) := by
  have he := (abs_le.mp (local_estimate M.μ (M.T j) (M.support j)
    (M.mean j) (M.var j) _ _ _ _ (M.size j) (M.scale j) hz hh)).2
  have hb := div_le_div_of_nonneg_right (local_peak hh hz) (show 0 ≤ M.p j by linarith [M.size j])
  apply le_trans _ (Real.add_one_le_exp _)
  rw [mul_one_div]
  linarith only [he,hb]

def mass (s : Finset P) := ∑ j ∈ s, 1/M.p j
def remainder (s : Finset P) := tiltConstant * ∑ j ∈ s, 1/(M.p j)^(3/2:ℝ)

theorem tilted [DecidableEq P] {s r : Finset P} (hrs : r ⊆ s)
    (z : P → ℂ) (hz : ∀ j ∈ s, ‖z j‖ = 1) {h : ℝ} (hh : |h| ≤ 2) :
    M.μ.avg (fun i => exp (h*short M r i) * square M s z i) ≤
      exp (peak h * mass M r + 5 * mass M (s \ r) + remainder M s) := by
  let u := fun j => if j ∈ r then h else 0
  let f := fun j x => exp (u j * (M.a j*x)) * localSquare (M.p j) (M.a j) (z j) x
  have eq (i) : exp (h*short M r i) * square M s z i = ∏ j ∈ s, f j (M.T j i) := by
    have e : h*short M r i = ∑ j ∈ s, u j * (M.a j*M.T j i) := by
      unfold short u
      simp only [ite_mul,zero_mul,← sum_filter,mul_sum]
      rw [show s.filter (fun j => j ∈ r) = r by ext j; simp; exact fun h => hrs h]
    rw [e,Real.exp_sum]
    unfold square f
    rw [prod_mul_distrib]
  simp_rw [eq]
  rw [M.independent]
  have hv : (∑ j ∈ s, peak (u j) * (1/M.p j)) =
      peak h * mass M r + 5 * mass M (s \ r) := by
    rw [← sum_sdiff hrs,add_comm]
    unfold mass
    rw [mul_sum,mul_sum]
    congr 1
    · exact sum_congr rfl fun j hj => by simp [u,hj]
    · exact sum_congr rfl fun j hj => by simp [u,(mem_sdiff.mp hj).2,peak]
  unfold remainder
  rw [← hv,mul_sum,← sum_add_distrib,Real.exp_sum]
  refine prod_le_prod ?_ (fun j hj => local_exp M j (hz j hj) (show |u j| ≤ 2 by
    unfold u; split <;> simp [hh]))
  intro j _
  exact sum_nonneg fun i _ => mul_nonneg (M.μ.nonneg i)
    (mul_nonneg (exp_pos _).le (sq_nonneg _))

end QuadraticTwists.Hilbert.Primes
