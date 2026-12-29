import HilbertPrimeModel
import QuadraticTwists.ModelProduct

/-! §28. Construct the independent finite model using the classical
one-dimensional Chebyshev quadrature. No choice of an ordering by norm
is needed, even when multiple prime ideals lie above the same prime. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Primes
open Finset Real QuadraticTwists.Typical
variable {P : Type} [Fintype P] [DecidableEq P] {m n : ℕ}
  (μ : Law n) (e : Fin m ≃ (P → Fin n))

def tensorLaw : Law m where
  w i := ∏ j, μ.w (e i j)
  nonneg _ := prod_nonneg fun _ _ => μ.nonneg _
  total := by
    rw [Equiv.sum_comp e (fun x => ∏ j, μ.w (x j)),
      ← Fintype.prod_sum (f := fun (_ : P) (i : Fin n) => μ.w i)]
    simp [μ.total]

theorem tensor_full (f : P → Fin n → ℝ) :
    (tensorLaw μ e).avg (fun i => ∏ j, f j (e i j)) = ∏ j, μ.avg (f j) := by
  simp only [Law.avg,tensorLaw,← prod_mul_distrib]
  rw [Equiv.sum_comp e (fun x => ∏ j, μ.w (x j)*f j (x j)),
    ← Fintype.prod_sum (f := fun j i => μ.w i * f j i)]

theorem tensor_sub (s : Finset P) (f : P → Fin n → ℝ) :
    (tensorLaw μ e).avg (fun i => ∏ j ∈ s, f j (e i j)) = ∏ j ∈ s, μ.avg (f j) := by
  let g := fun j i => if j ∈ s then f j i else 1
  have he (i) : ∏ j ∈ s, f j (e i j) = ∏ j, g j (e i j) := by
    rw [← prod_subset (subset_univ s) (f := fun j => g j (e i j))
      (fun j _ hj => if_neg hj)]
    exact prod_congr rfl fun j hj => (if_pos hj).symm
  simp_rw [he]
  rw [tensor_full,← prod_subset (subset_univ s) (f := fun j => μ.avg (g j))
    (fun j _ hj => by simp [g,hj,Law.avg,μ.total])]
  exact prod_congr rfl fun j hj => by simp [g,hj]

theorem marginal (j : P) (f : Fin n → ℝ) :
    (tensorLaw μ e).avg (fun i => f (e i j)) = μ.avg f := by
  simpa only [prod_singleton] using tensor_sub μ e {j} (fun _ => f)

/-- Orthogonality for every exponent vector up to the prescribed order N.
This is the identity coefficient used in the spectral comparison. -/
theorem quadrature_exists (p : P → ℝ) (hp : ∀ j, 2 ≤ p j) (N : ℕ) :
    ∃ (m : ℕ) (M : Model P m), M.p = p ∧ M.a = (fun j => 1/√(p j)) ∧
      ∀ k : P → ℕ, (∀ j, k j ≤ N) →
        M.μ.avg (fun i => ∏ j, U (k j) (M.T j i)) = if k = 0 then 1 else 0 := by
  obtain ⟨n,ν,t,ht,hq⟩ := one_quadrature (N+2)
  let d := Fintype.card (P → Fin n)
  let E : Fin d ≃ (P → Fin n) := (Fintype.equivFin _).symm
  let M : Model P d := {
    μ := tensorLaw ν E
    T := fun j i => t (E i j)
    p := p
    a := fun j => 1/√(p j)
    size := hp
    scale := fun j => by rw [div_pow,one_pow,sq_sqrt (by linarith [hp j])]
    support := fun _ _ => ht _
    mean := fun j => by
      rw [marginal ν E j t]
      exact hq 1 (mem_Icc.mpr ⟨by decide,by omega⟩)
    var := fun j => by
      rw [marginal ν E j (fun x => (t x)^2)]
      exact ProductRule.variance ν t (hq 2 (mem_Icc.mpr ⟨by decide,by omega⟩))
    independent := by
      intro s f
      rw [tensor_sub ν E s (fun j x => f j (t x))]
      exact prod_congr rfl fun j _ => (marginal ν E j (fun x => f j (t x))).symm }
  refine ⟨d,M,rfl,rfl,?_⟩
  intro k hk
  change (tensorLaw ν E).avg (fun i => ∏ j, U (k j) (t (E i j))) = _
  rw [tensor_full ν E (fun j x => U (k j) (t x))]
  split
  next he => simp [he,U,Law.avg,ν.total]
  next he =>
    obtain ⟨j,hj⟩ : ∃ j, k j ≠ 0 := by
      by_contra! h
      exact he (funext h)
    exact prod_eq_zero (mem_univ j) (hq _ (mem_Icc.mpr ⟨by omega, (hk j).trans (by omega)⟩))

end QuadraticTwists.Hilbert.Primes
