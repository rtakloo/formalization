import QuadraticTwists.ModelHecke
import QuadraticTwists.ChebyshevRule

/-! # Product quadrature for the independent Hecke model of §10

Use one copy of a finite quadrature rule at every prime through K.
Outside that range set the prime coordinates to zero and use the same
recurrence, so that the Hecke relation holds at unrestricted indices.
-/
noncomputable section
namespace QuadraticTwists.Typical
open Arithmetic.Sieve Finset

namespace ProductRule

variable {n m : ℕ} {P S : Finset ℕ} (μ : Law n) (t : Fin n → ℝ)
    (e : Fin m ≃ (↥P → Fin n))

def law (μ : Law n) (e : Fin m ≃ (↥P → Fin n)) : Law m where
  w i := ∏ p : P, μ.w (e i p)
  nonneg i := prod_nonneg fun p _ => μ.nonneg _
  total := by
    rw [Equiv.sum_comp e (fun j => ∏ p : P, μ.w (j p)),
      ← Fintype.prod_sum (f := fun (_ : P) (i : Fin n) => μ.w i)]
    simp [μ.total]

theorem full (f : ↥P → Fin n → ℝ) :
    (law μ e).avg (fun i => ∏ p : P, f p (e i p)) = ∏ p : P, μ.avg (f p) := by
  simp only [Law.avg,law,← prod_mul_distrib]
  rw [Equiv.sum_comp e (fun j => ∏ p : P, μ.w (j p)*f p (j p)),
    ← Fintype.prod_sum (f := fun p i => μ.w i * f p i)]

def axis (t : Fin n → ℝ) (e : Fin m ≃ (↥P → Fin n)) (i : Fin m) (p : ℕ) :=
  if hp : p ∈ P then t (e i ⟨p,hp⟩) else 0

theorem total : μ.avg (fun _ => 1) = 1 := by simp [Law.avg,μ.total]

theorem all_primes (f : ℕ → ℝ → ℝ) :
    (law μ e).avg (fun i => ∏ p ∈ P, f p (axis t e i p)) =
      ∏ p ∈ P, μ.avg (fun j => f p (t j)) := by
  have h (i : Fin m) : ∏ p ∈ P, f p (axis t e i p) = ∏ p : P, f p.val (t (e i p)) := by
    rw [← prod_coe_sort P (fun p => f p (axis t e i p))]
    exact prod_congr rfl fun p _ => by simp [axis,p.property]
  simp_rw [h]
  rw [← prod_coe_sort P (fun p => μ.avg (fun j => f p (t j)))]
  exact full μ e (fun p j => f p.val (t j))

theorem restrict (hs : S ⊆ P) (f : ℕ → ℝ → ℝ) :
    (law μ e).avg (fun i => ∏ p ∈ S, f p (axis t e i p)) =
      ∏ p ∈ S, μ.avg (fun j => f p (t j)) := by
  let g (p : ℕ) (x : ℝ) := if p ∈ S then f p x else 1
  have h (i : Fin m) : (∏ p ∈ S, f p (axis t e i p)) = ∏ p ∈ P, g p (axis t e i p) := by
    rw [← prod_subset hs (f := fun p => g p (axis t e i p))
      (fun p _ hp => if_neg hp)]
    exact prod_congr rfl fun p hp => (if_pos hp).symm
  simp_rw [h]
  rw [all_primes μ t e g,← prod_subset hs (f := fun p => μ.avg (fun j => g p (t j)))
    (fun p _ hp => by simp only [g,if_neg hp,total])]
  exact prod_congr rfl fun p hp => by simp only [g,if_pos hp]

theorem marginal {p : ℕ} (hp : p ∈ P) (f : ℝ → ℝ) :
    (law μ e).avg (fun i => f (axis t e i p)) = μ.avg (fun j => f (t j)) := by
  simpa only [prod_singleton] using restrict μ t e (singleton_subset_iff.mpr hp) (fun _ => f)

theorem independent (hs : S ⊆ P) (f : ↥S → ℝ → ℝ) :
    (law μ e).avg (fun i => ∏ p : S, f p (axis t e i p.val)) =
      ∏ p : S, (law μ e).avg (fun i => f p (axis t e i p.val)) := by
  let g (p : ℕ) : ℝ → ℝ := if h : p ∈ S then f ⟨p,h⟩ else fun _ => 1
  have he (p : S) : g p.val = f p := dif_pos p.property
  have h (i : Fin m) : (∏ p : S, f p (axis t e i p.val)) = ∏ p ∈ S, g p (axis t e i p) := by
    rw [← prod_coe_sort S (fun p => g p (axis t e i p))]
    exact prod_congr rfl fun p _ => by rw [he]
  simp_rw [h]
  rw [restrict μ t e hs g,← prod_coe_sort S (fun p => μ.avg (fun j => g p (t j)))]
  refine prod_congr rfl fun p _ => ?_
  rw [he]
  exact (marginal μ t e (hs p.property) (f p)).symm

theorem bounded (ht : ∀ j, |t j| ≤ 2) (i : Fin m) (p : ℕ) :
    |axis t e i p| ≤ 2 := by
  unfold axis
  split
  · exact ht _
  · norm_num

theorem prime_mem {K : ℝ} {p : ℕ} (hp : Nat.Prime p) (hk : (p:ℝ) ≤ K) :
    p ∈ primes K :=
  mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hk)),hp⟩

theorem valuation {m p : ℕ} (hp : Nat.Prime p) (hd : p ∣ m) (hm : 0 < m) :
    m.factorization p ∈ Icc 1 m := by
  refine mem_Icc.mpr ⟨hp.factorization_pos_of_dvd hm.ne' hd, ?_⟩
  exact Nat.factorization_le_of_le_pow (Nat.lt_pow_self hp.one_lt).le

variable {K : ℝ} (eK : Fin m ≃ (↥(primes K) → Fin n))

theorem variance (h : μ.avg (fun i => U 2 (t i)) = 0) :
    μ.avg (fun i => (t i)^2) = 1 := by
  simp only [Law.avg,U,mul_sub,sum_sub_distrib,mul_one,μ.total,← sq] at h
  exact sub_eq_zero.mp h

/-- Exact annihilation holds because every prime exponent of m lies
in the range of the one-coordinate quadrature. -/
theorem average (h : ∀ k ∈ Icc 1 ⌊K⌋₊, μ.avg (fun i => U k (t i)) = 0)
    (r : ℕ) (hr : 0 < r) (hle : (r:ℝ) ≤ K) :
    (law μ eK).avg (fun i => coefficient (axis t eK i) r) =
      if r = 1 then 1 else 0 := by
  by_cases ho : r = 1
  · simp [ho,coefficient,total]
  have hs : r.primeFactors ⊆ primes K := by
    intro p hp
    obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact prime_mem hp' ((Nat.cast_le.mpr (Nat.le_of_dvd hr hd)).trans hle)
  unfold coefficient
  rw [restrict μ t eK hs (fun p x => U (r.factorization p) x),if_neg ho]
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ho
  have hk := mem_Icc.mp (valuation hp hd hr)
  exact prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp,hd,hr.ne'⟩)
    (h _ (mem_Icc.mpr ⟨hk.1,hk.2.trans (Nat.le_floor hle)⟩))

end ProductRule

open ProductRule

/-- A product rule through K orthogonalizes the entire range of
integer indices used by the trace comparison. -/
theorem product_quadrature (h : OneQuadrature) : Quadrature := by
  intro K hk
  obtain ⟨n,μ,t,ht,havg⟩ := h ⌊K⌋₊
  let m := Fintype.card (↥(primes K) → Fin n)
  let e : Fin m ≃ (↥(primes K) → Fin n) := (Fintype.equivFin _).symm
  refine ⟨⟨m,law μ e,(fun i => coefficient (axis t e i)),?_,?_,?_,?_,?_,?_⟩⟩
  · intro i
    simp [coefficient]
  · exact fun _ => coefficient_hecke _
  · exact average μ t e havg
  · intro p hp i
    simp only [coefficient_prime _ hp]
    exact bounded t e ht i p
  · intro p hp hpK
    simp_rw [coefficient_prime _ hp]
    rw [marginal μ t e (prime_mem hp hpK) (fun x => x^2)]
    have h₂ : 2 ≤ ⌊K⌋₊ := Nat.le_floor (by norm_num; exact hk)
    exact variance μ t (havg 2 (mem_Icc.mpr ⟨by decide,h₂⟩))
  intro S hs f
  have hl (p : S) (i : Fin m) :
      coefficient (axis t e i) p.val = axis t e i p.val := coefficient_prime _ (hs p.val p.property).1
  simp_rw [hl]
  exact independent μ t e (fun p h => prime_mem (hs p h).1 (hs p h).2) f

/-- Existence of the full model without any quadrature hypothesis. -/
theorem quadrature : Quadrature := product_quadrature one_quadrature

end QuadraticTwists.Typical
