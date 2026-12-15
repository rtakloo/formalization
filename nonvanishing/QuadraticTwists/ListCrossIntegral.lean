import QuadraticTwists.ListCrossOpen
import QuadraticTwists.PairCharacter

/-! Normalized double inversion in §20.3. The Euler product is defined by
a tprod, and its convergence at both shifted arguments is proved below. -/

noncomputable section
namespace QuadraticTwists.Exceptions.PairEuler
open Complex MeasureTheory Exceptions.Laplace DirichletCharacter
open scoped ContDiff

variable {i j : ℕ} (P : Finset ℕ) (ψ : DirichletCharacter ℂ (i*j))

def crossG (s v : ℂ) : ℂ :=
  ∏' p : Nat.Primes, gfac p (entries i j P (ψ p) p).1 (entries i j P (ψ p) p).2.1
    (entries i j P (ψ p) p).2.2 (ψ p) ((p:ℂ)^(-s)) ((p:ℂ)^(-v))

def crossBase : ℂ :=
  cQ (i.primeFactors ∪ P) * cQ (j.primeFactors ∪ P) * ∏ p ∈ P, (1 - ψ p/p)⁻¹

def crossCoeff : ℕ → ℕ → ℂ :=
  pairF (fun p => (entries i j P (ψ p) p).1) (fun p => (entries i j P (ψ p) p).2.1)
    (fun p => (entries i j P (ψ p) p).2.2)

variable [NeZero (i*j)]

theorem cross_factor {s v : ℂ} (hs : 0 < s.re) (hv : 0 < v.re) :
    ∑' x : ℕ × ℕ, crossCoeff P ψ x.1 x.2 * (x.1:ℂ)^(-s) * (x.2:ℂ)^(-v) =
      riemannZeta (1+s) * riemannZeta (1+v) * LFunction ψ (1+s+v) /
        (LFunction ψ (1+s) * LFunction ψ (1+v)) * crossG P ψ s v := by
  obtain ⟨G,hG,e⟩ := listcross_factorization i j P ψ hs hv
  unfold crossG
  rw [hG.tprod_eq]
  exact e

theorem cross_bounds (hP : ∀ p ∈ P, p.Prime) {s v : ℂ} (hs : 0 < s.re) (hv : 0 < v.re) :
    let J := Ratio.splitJ (i*j*∏ p ∈ P, p)
    ‖crossG P ψ s v / crossBase P ψ - 1‖ ≤
      Real.exp ((‖s‖ + ‖v‖) * (8 * (4 * Real.log 2 * J + Real.log 2) +
        3328 * Ratio.zeta32)) - 1 ∧
    ‖crossG P ψ s v / crossBase P ψ‖ ≤
      Real.exp 32 * J^256 * Real.exp (1056 * Ratio.zeta32) := by
  obtain ⟨G,hG,_⟩ := listcross_factorization i j P ψ hs hv
  have h0 : i*j ≠ 0 := NeZero.ne _
  have hb : ∀ p : ℕ, p.Prime → p ∣ i*j → ψ p = 0 := by
    intro p hp hd
    apply MulChar.map_nonunit
    rw [ZMod.isUnit_iff_coprime]
    exact fun h => hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd h hd)
  unfold crossG
  rw [hG.tprod_eq]
  exact gratio_bounds (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0) hP
    (fun p => ψ p) (fun _ => norm_le_one ψ _) hb hs.le hv.le hG

def shifted (U t : ℝ) : ℂ := (1 + t*I)/U

theorem shifted_pos {U : ℝ} (hu : 0 < U) (t : ℝ) : 0 < (shifted U t).re := by
  simp [shifted, div_eq_mul_inv, ← ofReal_inv, hu]

def crossKernel (U : ℝ) (z w : ℂ) : ℂ :=
  let s := z/U
  let v := w/U
  (riemannZeta (1+s)/U) * (riemannZeta (1+v)/U) *
    (LFunction ψ 1 * LFunction ψ (1+(z+w)/U) / (LFunction ψ (1+s) * LFunction ψ (1+v))) *
    (crossG P ψ s v / crossBase P ψ)

theorem cross_integral {h : ℝ → ℝ} (hd : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    {U : ℝ} (hu : 0 < U) :
    (LFunction ψ 1 / ((U:ℂ)^2 * crossBase P ψ)) *
      (∑' x : ℕ × ℕ, crossCoeff P ψ x.1 x.2 * (h (Real.log x.1 / U) : ℂ) *
        (h (Real.log x.2 / U) : ℂ)) =
      ((1/(2*Real.pi))^2 : ℝ) * ∫ q : ℝ × ℝ, lap h (1 + q.1*I) * lap h (1 + q.2*I) *
        crossKernel P ψ U (1 + q.1*I) (1 + q.2*I) := by
  unfold crossCoeff
  rw [listcross_open (C := 4) (fun p hp => entries_bound i j P hp (norm_le_one ψ p)) hd hc hu,
    mul_left_comm, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  have e := cross_factor P ψ (shifted_pos hu q.1) (shifted_pos hu q.2)
  unfold crossCoeff shifted at e
  rw [e]
  simp only [crossKernel, div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring_nf
end QuadraticTwists.Exceptions.PairEuler
