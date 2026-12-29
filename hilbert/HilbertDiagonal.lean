import HilbertQuadrature
import HilbertTraceTransfer

/-! §28. Diagonal extraction for any finite Hecke polynomial represented
in the tensor Chebyshev basis. Also expand the unmollified prime square
directly, allowing distinct primes with equal norm. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Primes
open Finset QuadraticTwists.Typical
variable {P : Type} [Fintype P] [DecidableEq P] {ι : Type*} {n m N : ℕ}

def basis (k : P → ℕ) (t : P → ℝ) := ∏ j, U (k j) (t j)
def evaluate (c : Fin m → ℝ) (k : Fin m → P → ℕ) (t : P → ℝ) :=
  ∑ j, c j * basis (k j) t

omit [DecidableEq P] in
theorem diagonal (M : Model P n)
    (hq : ∀ k : P → ℕ, (∀ j, k j ≤ N) →
      M.μ.avg (fun i => ∏ j, U (k j) (M.T j i)) = if k = 0 then 1 else 0)
    (s : Finset ι) (w : ι → ℝ) (t : ι → P → ℝ)
    (c err : Fin m → ℝ) (k : Fin m → P → ℕ) (hk : ∀ i j, k i j ≤ N) (B : ℝ)
    (trace : ∀ j, |(∑ i ∈ s, w i * basis (k j) (t i)) -
      B * (if k j = 0 then 1 else 0)| ≤ err j) :
    |(∑ i ∈ s, w i * evaluate c k (t i)) -
      B * M.μ.avg (fun i => evaluate c k (fun j => M.T j i))| ≤ ∑ j, |c j| * err j := by
  let E : Expansion s w (fun i => evaluate c k (t i)) M.μ
      (fun i => evaluate c k (fun j => M.T j i)) B :=
    { m := m, c := c, err := err
      specTerm := fun j i => basis (k j) (t i)
      modelTerm := fun j i => basis (k j) (fun x => M.T x i)
      spec := fun _ _ => rfl
      model := fun _ => rfl
      trace := fun j => by
        unfold basis
        rw [hq (k j) (hk j)]
        exact trace j }
  exact discrepancy E

omit [Fintype P] in
theorem prime_square (s : Finset ι) (w : ι → ℝ) (t : P → ι → ℝ)
    (a : P → ℝ) (r : Finset P) {B ε : ℝ}
    (pair : ∀ j ∈ r, ∀ k ∈ r,
      |(∑ i ∈ s, w i * (t j i * t k i)) - (if j = k then B else 0)| ≤ ε) :
    |(∑ i ∈ s, w i * (∑ j ∈ r, a j * t j i)^2) - B * ∑ j ∈ r, a j^2| ≤
      ε * (∑ j ∈ r, |a j|)^2 := by
  have he : ∑ i ∈ s, w i * (∑ j ∈ r, a j * t j i)^2 =
      ∑ j ∈ r, ∑ k ∈ r, a j*a k * ∑ i ∈ s, w i * (t j i * t k i) := by
    simp only [sq,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hmain : B * ∑ j ∈ r, a j^2 =
      ∑ j ∈ r, ∑ k ∈ r, a j*a k * (if j = k then B else 0) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_eq_single_of_mem j hj,if_pos rfl]
    · ring
    intro k _ hkj
    rw [if_neg hkj.symm,mul_zero]
  rw [he,hmain,← sum_sub_distrib,sq,sum_mul,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [← sum_sub_distrib,mul_sum,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  rw [← mul_sub,abs_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left (pair j hj k hk) (by positivity)).trans_eq (by ring)

end QuadraticTwists.Hilbert.Primes
