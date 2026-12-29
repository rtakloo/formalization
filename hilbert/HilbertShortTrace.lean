import HilbertAbsorption

/-! §28. Apply the same single-index trace to the square of the short
sum. The independent quadratic moment is the exact reciprocal mass. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Real QuadraticTwists.Hilbert.Primes
variable {P ι : Type} [Fintype P] [DecidableEq P]

def primeForm (r : Finset P) (a : P → ℝ) : Form P where
  Idx := ↥r
  coef j := a j
  deg j := single j

theorem prime_value (r : Finset P) (a t : P → ℝ) :
    value (primeForm r a) t = ∑ j ∈ r, a j*t j := by
  rw [← sum_coe_sort r]
  simp only [value,primeForm,single_value]

theorem prime_budget (r : Finset P) (a : P → ℝ) :
    budget (primeForm r a) = 2 * ∑ j ∈ r, |a j| := by
  have h (j : P) : tau (single j) = 2 := by rw [← divisor_value,single_value]
  rw [← sum_coe_sort r,mul_sum]
  simp only [budget,primeForm,h,mul_comm]

theorem short_trace {p : P → ℝ} (hp : ∀ j, 2 ≤ p j) (r : Finset P)
    {K Y M B D : ℝ} (hk : 1 ≤ K) (hy : 0 ≤ Y) (hr : ∀ j ∈ r, p j ≤ Y)
    (hY : Y^2 ≤ K) (hm : (∑ j, 1/p j) ≤ M) (hd : 0 ≤ D)
    (s : Finset ι) (v : ι → ℝ) (t : ι → P → ℝ)
    (tr : ∀ k : P → ℕ, 1 ≤ size p k → size p k ≤ K →
      |(∑ i ∈ s, v i * basis k (t i)) - B * (if k = 0 then 1 else 0)| ≤
        D * K^(-3+1/4:ℝ) * (size p k)^(3/2+1/4:ℝ)) :
    |(∑ i ∈ s, v i * (∑ j ∈ r, 1/√(p j)*t i j)^2) - B * ∑ j ∈ r, 1/p j| ≤
      4*Y*M^2*(D/K) := by
  let a := fun j => 1/√(p j)
  let F := primeForm r a
  have hs : Supported p F Y := by
    intro i _
    change ↥r at i
    simpa [F,primeForm,single_size] using hr i i.property
  have ht : ∀ k : P → ℕ, size p k ≤ Y^2 →
      |(∑ i ∈ s, v i * basis k (t i)) - B * (if k = 0 then 1 else 0)| ≤ D/K := by
    intro k h
    have h1 : 1 ≤ size p k := Finset.prod_induction _ (fun z => 1 ≤ z)
      (fun x y hx hy' => by nlinarith) le_rfl (fun j _ => one_le_pow₀ (by linarith [hp j]))
    exact (tr k h1 (h.trans hY)).trans (trace_uniform hk (by linarith) (h.trans hY) hd)
  obtain ⟨m,N,hn,ha,h⟩ := compare hp (power F 2)
    (power_support (fun j => by linarith [hp j]) hs 2) s v t ht
  have he := variance N r
  unfold short at he
  rw [hn,ha] at he
  simp only [power_value,F,prime_value,a,he] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg hd (by linarith))
  apply (absolute_sum _).trans
  rw [power_budget,prime_budget,mul_pow]
  have h' := pow_le_pow_left₀ (by positivity) (short_sum hp r hr hm) 2
  rw [mul_pow,sq_sqrt hy] at h'
  nlinarith only [h']

end QuadraticTwists.Hilbert.Hecke
