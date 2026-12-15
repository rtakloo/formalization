import QuadraticTwists.Exceptions
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Data.Real.Pi.Bounds

/-!
# Ratios of Dirichlet values near one (§20.2, equation (20.2))

For a nonexceptional pair the primitive character inducing ψ has no
zero in the closed disk |s-1| ≤ R/U. We prove the ratio limit (20.2)
uniformly on bounded sets of the closed right half-plane, which
contains the lines Re z = Re w = 1 used in the paper.

* The primitive part uses only the Hadamard partial-fraction formulas
  for a primitive L-function, recorded in `Hadamard` as an external
  standard input (Davenport, *Multiplicative Number Theory*, Ch. 12),
  together with the classical comparison with -ζ'/ζ at real β > 1.
  The paper's deduction (bound of the real reciprocal sum at
  β = 1+R/U, passage to the reciprocal squares on the half-radius
  disk, and the second-derivative bound) is proved here. No
  holomorphic logarithm of L(s,ψ*) is needed: the second difference is
  controlled by Grönwall's inequality along a segment.
* The passage to the imprimitive function uses Mathlib's exact
  factorization `DirichletCharacter.LFunction_changeLevel`, with exact
  logarithms of the omitted Euler factors. Their second derivatives
  are bounded by 4 log p, summing to at most 4 log N. This is weaker
  than the manuscript's O((1+log log K)²) but suffices, since only
  o(U²) is used.
-/

noncomputable section
open Real Set Filter Topology Finset DirichletCharacter

namespace QuadraticTwists.Exceptions.Ratio

/-! ## A second difference without a logarithm -/


/-- The closed right half-disk in the shifted variable x = s-1. -/
def half (r : ℝ) : Set ℂ := Metric.closedBall (0:ℂ) r ∩ {c : ℂ | 0 ≤ c.re}

theorem half_convex (r : ℝ) : Convex ℝ (half r) :=
  (convex_closedBall _ _).inter (convex_halfSpace_re_ge _)

theorem mem_half {r : ℝ} {x : ℂ} : x ∈ half r ↔ ‖x‖ ≤ r ∧ 0 ≤ x.re := by
  simp [half, Metric.mem_closedBall]

/-- Mean value bound for the logarithmic derivative. -/
theorem logDeriv_lipschitz {L : ℂ → ℂ} {r D : ℝ}
    (hg : ∀ x ∈ half r, DifferentiableAt ℂ (logDeriv L) x)
    (hb : ∀ x ∈ half r, ‖deriv (logDeriv L) x‖ ≤ D)
    {x y : ℂ} (hx : x ∈ half r) (hy : y ∈ half r) :
    ‖logDeriv L y - logDeriv L x‖ ≤ D * ‖y - x‖ :=
  (half_convex r).norm_image_sub_le_of_norm_deriv_le hg hb hx hy

/-- A second-difference bound for a zero-free function, proved by Grönwall's
inequality along the segment t ↦ t z. No logarithm of L is needed. -/
theorem ratio_gronwall {L : ℂ → ℂ} {r D : ℝ}
    (hL : ∀ x ∈ half r, DifferentiableAt ℂ L x)
    (hne : ∀ x ∈ half r, L x ≠ 0)
    (hg : ∀ x ∈ half r, DifferentiableAt ℂ (logDeriv L) x)
    (hb : ∀ x ∈ half r, ‖deriv (logDeriv L) x‖ ≤ D)
    {z w : ℂ} (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) (hzw : ‖z‖ + ‖w‖ ≤ r) :
    ‖L 0 * L (z+w) / (L z * L w) - 1‖ ≤ Real.exp (D*‖z‖*‖w‖) - 1 := by
  have hD : 0 ≤ D := by
    have h0 : (0:ℂ) ∈ half r := mem_half.mpr ⟨by simp; linarith [norm_nonneg z, norm_nonneg w], by simp⟩
    exact (norm_nonneg _).trans (hb 0 h0)
  -- points on the two segments
  have hp1 (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (t:ℂ)*z ∈ half r := by
    refine mem_half.mpr ⟨?_, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg z, norm_nonneg w]
    · simp; exact mul_nonneg ht.1 hz
  have hp2 (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (t:ℂ)*z + w ∈ half r := by
    refine mem_half.mpr ⟨?_, ?_⟩
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg z, norm_nonneg w]
    · simp; exact add_nonneg (mul_nonneg ht.1 hz) hw
  have hw' : w ∈ half r := by simpa using hp2 0 ⟨le_rfl, zero_le_one⟩
  have h0' : (0:ℂ) ∈ half r := by simpa using hp1 0 ⟨le_rfl, zero_le_one⟩
  set c0 : ℂ := L 0 / L w with hc0
  let A : ℝ → ℂ := fun t => L ((t:ℂ)*z + w) * c0 / L ((t:ℂ)*z)
  let c : ℝ → ℂ := fun t => z * (logDeriv L ((t:ℂ)*z + w) - logDeriv L ((t:ℂ)*z))
  have hA (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt A (A t * c t) t := by
    have hl : HasDerivAt (fun s : ℝ => (s:ℂ)*z) z t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z)
    have h1 : HasDerivAt (fun s : ℝ => L ((s:ℂ)*z + w)) (deriv L ((t:ℂ)*z + w) * z) t :=
      (hL _ (hp2 t ht)).hasDerivAt.comp t (hl.add_const w)
    have h2 : HasDerivAt (fun s : ℝ => L ((s:ℂ)*z)) (deriv L ((t:ℂ)*z) * z) t :=
      (hL _ (hp1 t ht)).hasDerivAt.comp t hl
    have hn1 := hne _ (hp2 t ht)
    have hn2 := hne _ (hp1 t ht)
    have h := (h1.mul_const c0).div h2 hn2
    convert h using 1
    simp only [A, c, logDeriv_apply]
    field_simp
    ring
  let f : ℝ → ℂ := fun t => A t - 1
  have hf0 : ‖f 0‖ ≤ 0 := by
    have hLw := hne w hw'
    have hL0 := hne 0 h0'
    simp [f, A, c0]
    field_simp
  have hc (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖c t‖ ≤ D*‖z‖*‖w‖ := by
    have h := logDeriv_lipschitz hg hb (hp1 t ht) (hp2 t ht)
    simp only [c, norm_mul]
    rw [show (t:ℂ)*z + w - (t:ℂ)*z = w by ring] at h
    nlinarith [norm_nonneg z]
  set δ := D*‖z‖*‖w‖ with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hg' := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := fun t => A t * c t)
    (δ := 0) (K := δ) (ε := δ) (a := 0) (b := 1)
    (fun t ht => ((hA t ht).sub_const 1).continuousAt.continuousWithinAt)
    (fun t ht => ((hA t (Ico_subset_Icc_self ht)).sub_const 1).hasDerivWithinAt) hf0
    (fun t ht => by
      have h := hc t (Ico_subset_Icc_self ht)
      rw [norm_mul]
      calc ‖A t‖ * ‖c t‖ ≤ (‖f t‖ + 1) * δ := by
            apply mul_le_mul _ h (norm_nonneg _) (by positivity)
            calc ‖A t‖ = ‖f t + 1‖ := by simp [f]
              _ ≤ ‖f t‖ + ‖(1:ℂ)‖ := norm_add_le _ _
              _ = ‖f t‖ + 1 := by simp
        _ = δ * ‖f t‖ + δ := by ring)
    1 ⟨zero_le_one, le_rfl⟩
  have hval : f 1 = L 0 * L (z+w) / (L z * L w) - 1 := by
    simp only [f, A, c0, Complex.ofReal_one, one_mul]
    have := hne w hw'
    field_simp
    ring
  rw [← hval]
  refine hg'.trans (le_of_eq ?_)
  rcases eq_or_lt_of_le hδ0 with h|h
  · rw [← h, gronwallBound_K0]; simp
  · rw [gronwallBound_of_K_ne_0 h.ne']
    simp only [sub_zero, mul_one]
    field_simp


/-! ## The omitted Euler factors -/


/-- p^{-(1+x)} in the shifted variable. -/
def ep (p : ℕ) (x : ℂ) : ℂ := (p:ℂ)^(-(1+x))
/-- The omitted Euler factor 1 - a p^{-(1+x)}. -/
def fac (a : ℂ) (p : ℕ) (x : ℂ) : ℂ := 1 - a * ep p x
/-- Its logarithm. -/
def lfac (a : ℂ) (p : ℕ) (x : ℂ) : ℂ := Complex.log (fac a p x)
def lfac1 (a : ℂ) (p : ℕ) (x : ℂ) : ℂ := a * Real.log p * ep p x / fac a p x
def lfac2 (a : ℂ) (p : ℕ) (x : ℂ) : ℂ := -(a * (Real.log p)^2 * ep p x) / (fac a p x)^2

theorem norm_ep {p : ℕ} (hp : 0 < p) (x : ℂ) : ‖ep p x‖ = (p:ℝ)^(-(1+x.re)) := by
  rw [ep, Complex.norm_natCast_cpow_of_pos hp]; simp

theorem log_cast {p : ℕ} : Complex.log (p:ℂ) = ((Real.log p : ℝ) : ℂ) := by
  rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg p)]

theorem hasDerivAt_ep {p : ℕ} (hp : 0 < p) (x : ℂ) :
    HasDerivAt (ep p) (-(Real.log p) * ep p x) x := by
  have hf : HasDerivAt (fun y : ℂ => -(1+y)) (-1) x := by
    simpa using ((hasDerivAt_id x).const_add 1).neg
  have h := hf.const_cpow (c := (p:ℂ)) (Or.inl (by exact_mod_cast hp.ne'))
  convert h using 1
  rw [log_cast, ep]; ring

theorem ep_small {p : ℕ} (hp : 2 ≤ p) {x : ℂ} (hx : -1/2 < x.re) : ‖ep p x‖ < 1 := by
  rw [norm_ep (by omega)]
  apply Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < p)) (by linarith)

theorem ep_half {p : ℕ} (hp : 2 ≤ p) {x : ℂ} (hx : 0 ≤ x.re) : ‖ep p x‖ ≤ 1/2 := by
  rw [norm_ep (by omega)]
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  calc (p:ℝ)^(-(1+x.re)) ≤ (p:ℝ)^(-1:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = 1/p := by rw [Real.rpow_neg_one]; simp
    _ ≤ 1/2 := by gcongr

theorem fac_re {a : ℂ} (ha : ‖a‖ ≤ 1) {p : ℕ} (hp : 2 ≤ p) {x : ℂ} (hx : -1/2 < x.re) :
    0 < (fac a p x).re := by
  have h := ep_small hp hx
  have h1 : (a * ep p x).re ≤ ‖a * ep p x‖ := Complex.re_le_norm _
  rw [norm_mul] at h1
  have h2 : ‖a‖ * ‖ep p x‖ < 1 := by nlinarith [norm_nonneg a, norm_nonneg (ep p x)]
  simp only [fac, Complex.sub_re, Complex.one_re]
  linarith

theorem fac_ne {a : ℂ} (ha : ‖a‖ ≤ 1) {p : ℕ} (hp : 2 ≤ p) {x : ℂ} (hx : -1/2 < x.re) :
    fac a p x ≠ 0 := fun h => by
  have := fac_re ha hp hx; rw [h] at this; simp at this

theorem hasDerivAt_fac {a : ℂ} {p : ℕ} (hp : 0 < p) (x : ℂ) :
    HasDerivAt (fac a p) (a * Real.log p * ep p x) x := by
  have h := ((hasDerivAt_ep hp x).const_mul a).const_sub 1
  convert h using 1; ring

theorem hasDerivAt_lfac {a : ℂ} (ha : ‖a‖ ≤ 1) {p : ℕ} (hp : 2 ≤ p) {x : ℂ}
    (hx : -1/2 < x.re) : HasDerivAt (lfac a p) (lfac1 a p x) x := by
  have h := (hasDerivAt_fac (a := a) (by omega : 0 < p) x).clog
    (Or.inl (fac_re ha hp hx))
  simpa [lfac, lfac1] using h

theorem hasDerivAt_lfac1 {a : ℂ} (ha : ‖a‖ ≤ 1) {p : ℕ} (hp : 2 ≤ p) {x : ℂ}
    (hx : -1/2 < x.re) : HasDerivAt (lfac1 a p) (lfac2 a p x) x := by
  have hn := fac_ne ha hp hx
  have h := ((hasDerivAt_ep (by omega : 0 < p) x).const_mul (a * Real.log p)).div
    (hasDerivAt_fac (a := a) (by omega : 0 < p) x) hn
  convert h using 1
  simp only [lfac2, fac]
  field_simp
  ring

theorem log_le_self' {p : ℕ} (hp : 2 ≤ p) : Real.log p ≤ p := by
  have := Real.log_le_sub_one_of_pos (show (0:ℝ) < p by exact_mod_cast (by omega : 0 < p))
  linarith

theorem lfac2_bound {a : ℂ} (ha : ‖a‖ ≤ 1) {p : ℕ} (hp : 2 ≤ p) {x : ℂ} (hx : 0 ≤ x.re) :
    ‖lfac2 a p x‖ ≤ 4 * Real.log p := by
  have he := ep_half hp hx
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hfl : 1/2 ≤ ‖fac a p x‖ := by
    have h := norm_sub_norm_le (1:ℂ) (a * ep p x)
    rw [norm_mul] at h
    have : ‖a‖ * ‖ep p x‖ ≤ 1/2 := by nlinarith [norm_nonneg a, norm_nonneg (ep p x)]
    simp only [fac]; simp at h; linarith
  have hep : ‖ep p x‖ ≤ 1/p := by
    rw [norm_ep (by omega)]
    calc (p:ℝ)^(-(1+x.re)) ≤ (p:ℝ)^(-1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = 1/p := by rw [Real.rpow_neg_one]; simp
  have hpos : 0 < ‖fac a p x‖ := by linarith
  rw [lfac2, neg_div, norm_neg, norm_div, norm_pow, norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hl, div_le_iff₀ (by positivity)]
  have hq : (1/2:ℝ)^2 ≤ ‖fac a p x‖^2 := pow_le_pow_left₀ (by norm_num) hfl 2
  have hlp := log_le_self' hp
  have hp0 : (0:ℝ) < p := by linarith
  -- ‖a‖ * l^2 * ‖e‖ ≤ l^2 / p ≤ l = 4 l (1/2)^2
  have h1 : ‖a‖ * Real.log p ^ 2 * ‖ep p x‖ ≤ Real.log p ^ 2 * (1/p) := by
    have := mul_le_mul ha hep (norm_nonneg _) zero_le_one
    nlinarith [sq_nonneg (Real.log p)]
  have h2' : Real.log p ^ 2 * (1/p) ≤ Real.log p := by
    rw [mul_one_div, div_le_iff₀ hp0, sq]
    exact mul_le_mul_of_nonneg_left hlp hl
  nlinarith


/-! ## Product of the omitted factors -/

/-- Product of the omitted Euler factors in the shifted variable. -/
def eprod (S : Finset ℕ) (a : ℕ → ℂ) (x : ℂ) : ℂ := ∏ p ∈ S, fac (a p) p x
/-- Its exact logarithm, a finite sum of principal logarithms. -/
def lprod (S : Finset ℕ) (a : ℕ → ℂ) (x : ℂ) : ℂ := ∑ p ∈ S, lfac (a p) p x

theorem lprod_hasDerivAt {S : Finset ℕ} {a : ℕ → ℂ} (ha : ∀ p, ‖a p‖ ≤ 1)
    (hS : ∀ p ∈ S, 2 ≤ p) {y : ℂ} (hy : -1/2 < y.re) :
    HasDerivAt (lprod S a) (∑ p ∈ S, lfac1 (a p) p y) y := by
  have h := HasDerivAt.sum (u := S) (A := fun p => lfac (a p) p)
    (fun p hp => hasDerivAt_lfac (ha p) (hS p hp) hy)
  convert h using 1

theorem lprod1_hasDerivAt {S : Finset ℕ} {a : ℕ → ℂ} (ha : ∀ p, ‖a p‖ ≤ 1)
    (hS : ∀ p ∈ S, 2 ≤ p) {y : ℂ} (hy : -1/2 < y.re) :
    HasDerivAt (fun x => ∑ p ∈ S, lfac1 (a p) p x) (∑ p ∈ S, lfac2 (a p) p y) y := by
  have h := HasDerivAt.sum (u := S) (A := fun p => lfac1 (a p) p)
    (fun p hp => hasDerivAt_lfac1 (ha p) (hS p hp) hy)
  convert h using 1

theorem deriv_lprod_eq {S : Finset ℕ} {a : ℕ → ℂ} (ha : ∀ p, ‖a p‖ ≤ 1)
    (hS : ∀ p ∈ S, 2 ≤ p) {x : ℂ} (hx : -1/2 < x.re) :
    deriv (lprod S a) =ᶠ[𝓝 x] fun y => ∑ p ∈ S, lfac1 (a p) p y := by
  have ho : IsOpen {y : ℂ | -1/2 < y.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [ho.mem_nhds hx] with y hy using (lprod_hasDerivAt ha hS hy).deriv

/-- The omitted factors satisfy the hypotheses of `LogData` on every
half-disk, with second-derivative bound 4 ∑ log p. -/
theorem eprod_logData {S : Finset ℕ} {a : ℕ → ℂ} (ha : ∀ p, ‖a p‖ ≤ 1)
    (hS : ∀ p ∈ S, 2 ≤ p) (r : ℝ) :
    LogData (eprod S a) (lprod S a) r (4 * ∑ p ∈ S, Real.log p) where
  eqn x hx _ := by
    rw [eprod, lprod, Complex.exp_sum]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [lfac, Complex.exp_log (fac_ne (ha p) (hS p hp) (by linarith))]
  diff x hx _ := (lprod_hasDerivAt ha hS (by linarith)).differentiableAt
  diff' x hx _ := ((deriv_lprod_eq ha hS (by linarith)).differentiableAt_iff).mpr
    (lprod1_hasDerivAt ha hS (by linarith)).differentiableAt
  second x hx _ := by
    rw [(deriv_lprod_eq ha hS (by linarith)).deriv_eq,
      (lprod1_hasDerivAt ha hS (by linarith)).deriv, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => lfac2_bound (ha p) (hS p hp) hx)

/-- ∑_{p | n} log p ≤ log n. -/
theorem sum_log_primeFactors (n : ℕ) (hn : n ≠ 0) :
    ∑ p ∈ n.primeFactors, Real.log p ≤ Real.log n := by
  have hpos : ∀ p ∈ n.primeFactors, (p:ℝ) ≠ 0 := fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [← Real.log_prod _ _ hpos]
  apply Real.log_le_log
  · exact Finset.prod_pos fun p hp => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  · rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

/-! ## The external Hadamard input for primitive characters -/

/-- Standard analytic input for primitive nontrivial Dirichlet
characters χ modulo N, with an absolute constant C.

* `zeros`: a family ρ of zeros of L(s,χ) (counted with multiplicity
  in the intended instance) in Re s ≤ 1. Only the fact that they are
  zeros, and the two formulas below, are used.
* `real`: for 1 < β ≤ 2, |L'/L(β,χ)| ≤ -ζ'/ζ(β) ≤ 1/(β-1) + C, and the
  real part of the Hadamard formula, Davenport Ch. 12 (formulas for
  L'/L and Re B(χ) = -∑ Re 1/ρ):
  ∑ Re 1/(β-ρ) = Re L'/L(β,χ) + ½ log(N/π) + ½ Re ψ((β+a)/2),
  where the digamma term g is bounded by C on this range.
* `second`: differentiating the partial-fraction formula,
  (L'/L)'(s) = -∑ 1/(s-ρ)² - ¼ ψ'((s+a)/2), with the trigamma term G
  bounded by C for 1/2 ≤ Re s ≤ 2, |Im s| ≤ 1, at nonzeros s.

The paper invokes these as "the Hadamard product of the completed
primitive Dirichlet function", "logarithmic differentiation" and
"|L'/L(β,ψ*)| ≤ -ζ'/ζ(β)". -/
structure Hadamard (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  spec : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → χ ≠ 1 →
    ∃ (ι : Type) (ρ : ι → ℂ),
      (∀ i, LFunction χ (ρ i) = 0 ∧ (ρ i).re ≤ 1) ∧
      (∀ β : ℝ, 1 < β → β ≤ 2 →
        ‖logDeriv (LFunction χ) β‖ ≤ 1/(β-1) + C ∧
        ∃ g : ℝ, |g| ≤ C ∧ HasSum (fun i => (((β:ℂ) - ρ i)⁻¹).re)
          ((logDeriv (LFunction χ) β).re + Real.log (N/π)/2 + g)) ∧
      (∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 2 → |s.im| ≤ 1 → LFunction χ s ≠ 0 →
        ∃ G : ℂ, ‖G‖ ≤ C ∧
          deriv (logDeriv (LFunction χ)) s = -(∑' i, ((s - ρ i)^2)⁻¹) + G)

/-- The second-derivative bound of §20.2 for the primitive function on
the half-radius disk: O(U²/R) with u = R/U and log K ≍ U. -/
theorem primitive_second {C : ℝ} (hH : Hadamard C) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hp : χ.IsPrimitive) (h1 : χ ≠ 1)
    {u K : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hNK : (N:ℝ) ≤ K)
    (hfree : ∀ s : ℂ, ‖s - 1‖ ≤ u → LFunction χ s ≠ 0)
    {s : ℂ} (hs : ‖s - 1‖ ≤ u/2) :
    ‖deriv (logDeriv (LFunction χ)) s‖ ≤ (16/u)*(1/u + 2*C + Real.log K/2) + C := by
  obtain ⟨ι,ρ,hz,hβ,h2⟩ := hH.spec N χ hp h1
  have hC := hH.nonneg
  have hfar (i : ι) : u < ‖ρ i - 1‖ := by
    by_contra h
    exact hfree (ρ i) (not_lt.mp h) (hz i).1
  obtain ⟨hlog,g,hg,hsum⟩ := hβ (1+u) (by linarith) (by linarith)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hnn (i : ι) : 0 ≤ (((((1+u:ℝ)):ℂ) - ρ i)⁻¹).re := by
    rw [Complex.inv_re]
    apply div_nonneg _ (Complex.normSq_nonneg _)
    simp only [Complex.sub_re, Complex.ofReal_re]
    linarith [(hz i).2]
  set B := 1/u + 2*C + Real.log K/2 with hBdef
  have hB (t : Finset ι) : ∑ i ∈ t, (((1+(u:ℂ)) - ρ i)⁻¹).re ≤ B := by
    have h := sum_le_hasSum t (fun i _ => hnn i) hsum
    have hcast : (((1+u:ℝ)):ℂ) = 1 + (u:ℂ) := by push_cast; ring
    simp only [hcast] at h
    have hre := Complex.re_le_norm (logDeriv (LFunction χ) (1+(u:ℂ)))
    have hl : Real.log (N/π) ≤ Real.log K := by
      apply Real.log_le_log (by positivity)
      calc (N:ℝ)/π ≤ N := div_le_self (by linarith) (by linarith [Real.pi_gt_three])
        _ ≤ K := hNK
    have hlog' : ‖logDeriv (LFunction χ) (1+(u:ℂ))‖ ≤ 1/u + C := by
      rw [← hcast]; simpa using hlog
    have := le_abs_self g
    linarith
  have hd (i : ι) : 1 / ‖s - ρ i‖^2 ≤ (16/u) * (((1+(u:ℂ)) - ρ i)⁻¹).re :=
    zero_distance hu (hz i).2 (hfar i) hs
  have hb0 : 0 ≤ (16/u)*B := by
    have := hB ∅; simp at this; positivity
  have hfs (t : Finset ι) : ∑ i ∈ t, ‖((s - ρ i)^2)⁻¹‖ ≤ (16/u)*B := by
    calc ∑ i ∈ t, ‖((s - ρ i)^2)⁻¹‖ = ∑ i ∈ t, 1 / ‖s - ρ i‖^2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_inv, norm_pow, one_div]
      _ ≤ ∑ i ∈ t, (16/u) * (((1+(u:ℂ)) - ρ i)⁻¹).re := Finset.sum_le_sum fun i _ => hd i
      _ = (16/u) * ∑ i ∈ t, (((1+(u:ℂ)) - ρ i)⁻¹).re := by rw [Finset.mul_sum]
      _ ≤ (16/u)*B := mul_le_mul_of_nonneg_left (hB t) (by positivity)
  have hsm : Summable fun i => ‖((s - ρ i)^2)⁻¹‖ :=
    summable_of_sum_le (fun i => norm_nonneg _) hfs
  have hre : 1/2 ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| ≤ 1 := by
    have h1' := Complex.abs_re_le_norm (s - 1)
    have h2' := Complex.abs_im_le_norm (s - 1)
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h1' h2'
    have := abs_le.mp (h1'.trans hs)
    refine ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨G,hG,heq⟩ := h2 s hre.1 hre.2.1 hre.2.2 (hfree s (by linarith))
  rw [heq]
  calc ‖-(∑' i, ((s - ρ i)^2)⁻¹) + G‖ ≤ ‖∑' i, ((s - ρ i)^2)⁻¹‖ + ‖G‖ := by
        rw [← norm_neg (∑' i, ((s - ρ i)^2)⁻¹)]; exact norm_add_le _ _
    _ ≤ (16/u)*B + C := add_le_add
        ((norm_tsum_le_tsum_norm hsm).trans (tsum_le_of_sum_le' hb0 hfs)) hG

/-! ## Factorization through the primitive character -/

theorem changeLevel_primitive {N : ℕ} (χ : DirichletCharacter ℂ N) :
    χ = changeLevel (conductor_dvd_level χ) χ.primitiveCharacter :=
  (factorsThrough_conductor χ).choose_spec.choose_spec

theorem primitive_ne_one {N : ℕ} (χ : DirichletCharacter ℂ N) (h : χ ≠ 1) :
    χ.primitiveCharacter ≠ 1 := fun h' => by
  apply h
  rw [changeLevel_primitive χ, h', map_one]

instance conductor_neZero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    NeZero χ.conductor := ⟨conductor_ne_zero χ (NeZero.ne N)⟩

/-- Coefficients of the omitted factors. -/
def coeff {N : ℕ} (χ : DirichletCharacter ℂ N) (p : ℕ) : ℂ := χ.primitiveCharacter p

theorem coeff_le {N : ℕ} (χ : DirichletCharacter ℂ N) (p : ℕ) : ‖coeff χ p‖ ≤ 1 :=
  norm_le_one _ _

theorem factor_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (h : χ ≠ 1) (x : ℂ) :
    LFunction χ (1+x) =
      LFunction χ.primitiveCharacter (1+x) * eprod N.primeFactors (coeff χ) x := by
  have e := LFunction_changeLevel (conductor_dvd_level χ) χ.primitiveCharacter
    (s := 1+x) (Or.inl (primitive_ne_one χ h))
  rw [← changeLevel_primitive χ] at e
  rw [e, eprod]
  rfl

theorem logDeriv_shift (f : ℂ → ℂ) :
    logDeriv (fun x => f (1+x)) = fun x => logDeriv f (1+x) := by
  funext x
  simp only [logDeriv_apply, deriv_comp_const_add]

/-- The ratio for the imprimitive function at increments z, w in the
half-disk of radius u/2, for a single character. -/
theorem ratio_bound {C : ℝ} (hH : Hadamard C) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (h1 : χ ≠ 1)
    {u K : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hNK : (N:ℝ) ≤ K)
    (hfree : ∀ s : ℂ, ‖s - 1‖ ≤ u → LFunction χ.primitiveCharacter s ≠ 0)
    {z w : ℂ} (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) (hzw : ‖z‖ + ‖w‖ ≤ u/2)
    (hsmall : 4 * Real.log K * ‖z‖ * ‖w‖ ≤ 1) :
    ‖LFunction χ 1 * LFunction χ (1+(z+w)) / (LFunction χ (1+z) * LFunction χ (1+w)) - 1‖ ≤
      (Real.exp (((16/u)*(1/u + 2*C + Real.log K/2) + C)*‖z‖*‖w‖) - 1) *
          (1 + 2*(4*Real.log K*‖z‖*‖w‖)) + 2*(4*Real.log K*‖z‖*‖w‖) := by
  set χs := χ.primitiveCharacter
  have hs1 : χs ≠ 1 := primitive_ne_one χ h1
  have hprim : χs.IsPrimitive := primitiveCharacter_isPrimitive χ
  have hcN : (χ.conductor:ℝ) ≤ K :=
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N))
      (conductor_dvd_level χ))).trans hNK
  set Lp : ℂ → ℂ := fun x => LFunction χs (1+x) with hLp
  set E : ℂ → ℂ := eprod N.primeFactors (coeff χ) with hE
  have hS : ∀ p ∈ N.primeFactors, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hdiff : Differentiable ℂ (LFunction χs) := differentiable_LFunction hs1
  have hdd : Differentiable ℂ (deriv (LFunction χs)) := fun x =>
    ((hdiff.differentiableOn.deriv isOpen_univ) x (mem_univ x)).differentiableAt
      (Filter.univ_mem)
  -- primitive part by Grönwall
  have hmem (x : ℂ) (hx : x ∈ half (u/2)) : ‖(1+x) - 1‖ ≤ u/2 := by
    simpa using (mem_half.mp hx).1
  have hA := ratio_gronwall (L := Lp) (r := u/2)
    (D := (16/u)*(1/u + 2*C + Real.log K/2) + C)
    (fun x _ => (hdiff (1+x)).comp x ((differentiableAt_id).const_add 1))
    (fun x hx => hfree (1+x) ((hmem x hx).trans (by linarith)))
    (fun x hx => by
      rw [logDeriv_shift]
      have hne := hfree (1+x) ((hmem x hx).trans (by linarith))
      exact (((hdd (1+x)).div (hdiff (1+x)) hne)).comp x ((differentiableAt_id).const_add 1))
    (fun x hx => by
      rw [logDeriv_shift, deriv_comp_const_add (fun y => logDeriv (LFunction χs) y)]
      exact primitive_second hH χs hprim hs1 hu hu1 hcN hfree (hmem x hx))
    hz hw hzw
  -- Euler part by exact logarithms
  have hD := eprod_logData (coeff_le χ) hS (u/2)
  have hEr := ratio hD hz hw hzw
  have hEb := mixed_difference (lprod N.primeFactors (coeff χ)) hD.diff hD.diff' hD.second hz hw hzw
  have hlogN : 4 * ∑ p ∈ N.primeFactors, Real.log p ≤ 4 * Real.log K := by
    have := sum_log_primeFactors N (NeZero.ne N)
    have hl : Real.log N ≤ Real.log K :=
      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)) hNK
    linarith
  set X := lprod N.primeFactors (coeff χ) 0 + lprod N.primeFactors (coeff χ) (z+w) -
    lprod N.primeFactors (coeff χ) z - lprod N.primeFactors (coeff χ) w
  have hX : ‖X‖ ≤ 4*Real.log K*‖z‖*‖w‖ := by
    refine hEb.trans ?_
    rw [mul_assoc, mul_assoc (4*Real.log K), mul_comm ‖w‖]
    exact mul_le_mul_of_nonneg_right hlogN (by positivity)
  have hX1 : ‖X‖ ≤ 1 := hX.trans hsmall
  have hb1 : ‖Complex.exp X - 1‖ ≤ 2*(4*Real.log K*‖z‖*‖w‖) :=
    (Complex.norm_exp_sub_one_le hX1).trans (by linarith)
  -- nonvanishing at the four points
  have hp0 : (0:ℂ) ∈ half (u/2) := mem_half.mpr ⟨by simp; linarith [norm_nonneg z, norm_nonneg w], le_rfl⟩
  have hpz : z ∈ half (u/2) := mem_half.mpr ⟨by linarith [norm_nonneg w], hz⟩
  have hpw : w ∈ half (u/2) := mem_half.mpr ⟨by linarith [norm_nonneg z], hw⟩
  have hLne (x : ℂ) (hx : x ∈ half (u/2)) : Lp x ≠ 0 :=
    hfree (1+x) ((hmem x hx).trans (by linarith))
  have hEne (x : ℂ) (hx : x ∈ half (u/2)) : E x ≠ 0 := by
    rw [hE, eprod]
    exact Finset.prod_ne_zero_iff.mpr fun p hp =>
      fac_ne (coeff_le χ p) (hS p hp) (by linarith [(mem_half.mp hx).2])
  have hfz := factor_eq χ h1 z
  have hfw := factor_eq χ h1 w
  have hfzw := factor_eq χ h1 (z+w)
  have hf0 := factor_eq χ h1 0
  rw [add_zero] at hf0
  rw [hf0, hfz, hfw, hfzw]
  have key : LFunction χs 1 * E 0 * (LFunction χs (1+(z+w)) * E (z+w)) /
      (LFunction χs (1+z) * E z * (LFunction χs (1+w) * E w)) =
      (Lp 0 * Lp (z+w) / (Lp z * Lp w)) * (E 0 * E (z+w) / (E z * E w)) := by
    simp only [hLp, add_zero]
    have := hLne z hpz; have := hLne w hpw; have := hEne z hpz; have := hEne w hpw
    field_simp
    ring
  rw [show eprod N.primeFactors (coeff χ) = E from rfl, key, hEr]
  set a := Lp 0 * Lp (z+w) / (Lp z * Lp w)
  have hsplit : a * Complex.exp X - 1 = (a - 1) * Complex.exp X + (Complex.exp X - 1) := by ring
  rw [hsplit]
  have hexp : ‖Complex.exp X‖ ≤ 1 + 2*(4*Real.log K*‖z‖*‖w‖) := by
    calc ‖Complex.exp X‖ = ‖(Complex.exp X - 1) + 1‖ := by ring_nf
      _ ≤ ‖Complex.exp X - 1‖ + ‖(1:ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by simp; linarith
  have hlK : 0 ≤ Real.log K := Real.log_nonneg (by
    have : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
    linarith)
  have hC := hH.nonneg
  have hδ : 0 ≤ ((16/u)*(1/u + 2*C + Real.log K/2) + C)*‖z‖*‖w‖ := by positivity
  have he := Real.add_one_le_exp (((16/u)*(1/u + 2*C + Real.log K/2) + C)*‖z‖*‖w‖)
  refine (norm_add_le _ _).trans (add_le_add ?_ hb1)
  rw [norm_mul]
  exact mul_le_mul hA hexp (norm_nonneg _) (by linarith)

/-! ## Equation (20.2), uniformly on bounded sets -/

/-- Equation (20.2), uniformly over all characters at each stage. For list
sizes t → ∞ with t ≤ K and K → ∞, eventually in k the ratio is within ε of
one for **every** nontrivial Dirichlet character χ of level N ≤ K whose
primitive character has no zero in |s-1| ≤ R/U (the nonexceptional
condition), and all z, w in the closed right half-plane with
‖z‖, ‖w‖ ≤ M. Here U = θ log K and `radius θ K t` = √(log t)/U. This is
the paper's "uniformly" over nonexceptional pairs. -/
theorem ratio_all {C : ℝ} (hH : Hadamard C) {θ : ℝ} (hθ : 0 < θ)
    {K t : ℕ → ℝ} (hK : Tendsto K atTop atTop)
    (ht : Tendsto t atTop atTop) (htK : ∀ᶠ k in atTop, t k ≤ K k)
    (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      (N : ℝ) ≤ K k →
      (∀ s : ℂ, ‖s - 1‖ ≤ radius θ (K k) (t k) → LFunction χ.primitiveCharacter s ≠ 0) →
      ∀ z w : ℂ, 0 ≤ z.re → 0 ≤ w.re → ‖z‖ ≤ M → ‖w‖ ≤ M →
      ‖LFunction χ 1 * LFunction χ (1 + (z+w)/((θ*Real.log (K k) : ℝ) : ℂ)) /
        (LFunction χ (1 + z/((θ*Real.log (K k) : ℝ) : ℂ)) *
          LFunction χ (1 + w/((θ*Real.log (K k) : ℝ) : ℂ))) - 1‖ ≤ ε := by
  have hC := hH.nonneg
  set m := max M 1 with hm
  have hm1 : 1 ≤ m := le_max_right _ _
  set U : ℕ → ℝ := fun k => θ*Real.log (K k) with hUdef
  have hU : Tendsto U atTop atTop :=
    (Real.tendsto_log_atTop.comp hK).const_mul_atTop hθ
  have hR := R_limit ht
  have hRi : Tendsto (fun k => (R (t k))⁻¹) atTop (𝓝 0) := hR.inv_tendsto_atTop
  have hUi : Tendsto (fun k => (U k)⁻¹) atTop (𝓝 0) := hU.inv_tendsto_atTop
  set e1 : ℕ → ℝ := fun k => ((16/radius θ (K k) (t k))*(1/radius θ (K k) (t k) + 2*C +
    Real.log (K k)/2) + C) * (m/U k)^2 with he1
  set e2 : ℕ → ℝ := fun k => 4*Real.log (K k)*(m/U k)^2 with he2
  have hpos : ∀ᶠ k in atTop, 0 < U k ∧ 0 < R (t k) := by
    filter_upwards [hU.eventually (eventually_gt_atTop 0),
      hR.eventually (eventually_gt_atTop 0)] with k a b using ⟨a,b⟩
  have he1' : Tendsto e1 atTop (𝓝 0) := by
    have hlim : Tendsto (fun k => 16*m^2*((R (t k))⁻¹)^2 +
        32*C*m^2*((R (t k))⁻¹*(U k)⁻¹) + 8*m^2/θ*(R (t k))⁻¹ + C*m^2*((U k)⁻¹)^2)
        atTop (𝓝 0) := by
      have := ((((hRi.pow 2).const_mul (16*m^2)).add ((hRi.mul hUi).const_mul (32*C*m^2))).add
        (hRi.const_mul (8*m^2/θ))).add ((hUi.pow 2).const_mul (C*m^2))
      simpa using this
    apply hlim.congr'
    filter_upwards [hpos] with k hk
    obtain ⟨hu, hr⟩ := hk
    have hl : Real.log (K k) = U k / θ := by simp only [hUdef]; field_simp
    have hrad : radius θ (K k) (t k) = R (t k) / U k := rfl
    simp only [he1]
    rw [hrad, hl]
    have := hu.ne'; have := hr.ne'; have := hθ.ne'
    field_simp
    ring
  have he2' : Tendsto e2 atTop (𝓝 0) := by
    have hlim : Tendsto (fun k => 4*m^2/θ*(U k)⁻¹) atTop (𝓝 0) := by
      simpa using hUi.const_mul (4*m^2/θ)
    apply hlim.congr'
    filter_upwards [hpos] with k hk
    have hl : Real.log (K k) = U k / θ := by simp only [hUdef]; field_simp
    simp only [he2]
    rw [hl]
    have := hk.1.ne'; have := hθ.ne'
    field_simp
    ring
  have hη : Tendsto (fun k => (Real.exp (e1 k) - 1)*(1 + 2*e2 k) + 2*e2 k) atTop (𝓝 0) := by
    have hx : Tendsto (fun k => Real.exp (e1 k) - 1) atTop (𝓝 0) := by
      have := (Real.continuous_exp.tendsto 0).comp he1'
      simpa using this.sub_const 1
    simpa using (hx.mul ((he2'.const_mul 2).const_add 1)).add (he2'.const_mul 2)
  have hrad := radius_limit hθ ht htK
  filter_upwards [hpos, htK, ht.eventually (eventually_gt_atTop 1),
    hrad.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1)),
    hR.eventually (eventually_ge_atTop (4*m)),
    he2'.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1)),
    hη.eventually (ge_mem_nhds hε)] with k hk htk ht1 hu1 hR4 he21 hηk
  intro N _ χ h1 hn hf z w hz hw hzM hwM
  obtain ⟨hU0, hR0⟩ := hk
  have hu := (radius_bounds hθ ht1 htk).1
  set u := radius θ (K k) (t k) with hudef
  have hur : u = R (t k) / U k := rfl
  set Uc : ℂ := ((θ*Real.log (K k) : ℝ) : ℂ)
  have hUc : ‖Uc‖ = U k := by
    simp only [Uc, Complex.norm_real, Real.norm_eq_abs]; exact abs_of_pos hU0
  set z' := z / Uc
  set w' := w / Uc
  have hz' : 0 ≤ z'.re := by
    simp only [z', Uc, Complex.div_ofReal_re]; exact div_nonneg hz hU0.le
  have hw' : 0 ≤ w'.re := by
    simp only [w', Uc, Complex.div_ofReal_re]; exact div_nonneg hw hU0.le
  have hnz : ‖z'‖ ≤ m/U k := by
    simp only [z', norm_div, hUc]
    exact div_le_div_of_nonneg_right (hzM.trans (le_max_left _ _)) hU0.le
  have hnw : ‖w'‖ ≤ m/U k := by
    simp only [w', norm_div, hUc]
    exact div_le_div_of_nonneg_right (hwM.trans (le_max_left _ _)) hU0.le
  have hzw : ‖z'‖ + ‖w'‖ ≤ u/2 := by
    have : 2*(m/U k) ≤ u/2 := by
      rw [hur, div_div, le_div_iff₀ (by positivity)]
      field_simp
      rw [div_le_iff₀ hU0]
      nlinarith
    linarith
  have hlK : 0 ≤ Real.log (K k) := le_of_lt (by
    have : 0 < θ*Real.log (K k) := hU0
    exact pos_of_mul_pos_right this hθ.le)
  have hzz : ‖z'‖*‖w'‖ ≤ (m/U k)^2 := by
    rw [sq]; exact mul_le_mul hnz hnw (norm_nonneg _) (by positivity)
  have hsm : 4*Real.log (K k)*‖z'‖*‖w'‖ ≤ e2 k := by
    simp only [he2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzz hlK) (by norm_num)
  have hb := ratio_bound hH χ h1 hu hu1 hn hf hz' hw' hzw (hsm.trans he21)
  rw [show (z+w)/Uc = z' + w' by simp only [z', w']; ring]
  refine hb.trans (hηk.trans' ?_)
  have hD : 0 ≤ (16/u)*(1/u + 2*C + Real.log (K k)/2) + C := by positivity
  have h1' : Real.exp (((16/u)*(1/u + 2*C + Real.log (K k)/2) + C)*‖z'‖*‖w'‖) - 1 ≤
      Real.exp (e1 k) - 1 := by
    simp only [sub_le_sub_iff_right, Real.exp_le_exp, he1, mul_assoc]
    exact mul_le_mul_of_nonneg_left hzz hD
  have h0 : 0 ≤ Real.exp (((16/u)*(1/u + 2*C + Real.log (K k)/2) + C)*‖z'‖*‖w'‖) - 1 := by
    have := Real.add_one_le_exp (((16/u)*(1/u + 2*C + Real.log (K k)/2) + C)*‖z'‖*‖w'‖)
    have : 0 ≤ ((16/u)*(1/u + 2*C + Real.log (K k)/2) + C)*‖z'‖*‖w'‖ := by positivity
    linarith
  have h2' : 0 ≤ 4*Real.log (K k)*‖z'‖*‖w'‖ := by positivity
  nlinarith [mul_le_mul h1' (show 1 + 2*(4*Real.log (K k)*‖z'‖*‖w'‖) ≤ 1 + 2*e2 k by linarith)
    (by linarith) (by linarith [h0, h1'])]

/-- Equation (20.2) along a sequence of nonexceptional characters. -/
theorem ratio_uniform {C : ℝ} (hH : Hadamard C) {θ : ℝ} (hθ : 0 < θ)
    {N : ℕ → ℕ} [∀ k, NeZero (N k)] (χ : ∀ k, DirichletCharacter ℂ (N k))
    (h1 : ∀ k, χ k ≠ 1) {K t : ℕ → ℝ} (hK : Tendsto K atTop atTop)
    (ht : Tendsto t atTop atTop) (htK : ∀ᶠ k in atTop, t k ≤ K k)
    (hN : ∀ᶠ k in atTop, (N k : ℝ) ≤ K k)
    (hfree : ∀ᶠ k in atTop, ∀ s : ℂ, ‖s - 1‖ ≤ radius θ (K k) (t k) →
      LFunction (χ k).primitiveCharacter s ≠ 0)
    (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ z w : ℂ, 0 ≤ z.re → 0 ≤ w.re → ‖z‖ ≤ M → ‖w‖ ≤ M →
      ‖LFunction (χ k) 1 * LFunction (χ k) (1 + (z+w)/((θ*Real.log (K k) : ℝ) : ℂ)) /
        (LFunction (χ k) (1 + z/((θ*Real.log (K k) : ℝ) : ℂ)) *
          LFunction (χ k) (1 + w/((θ*Real.log (K k) : ℝ) : ℂ))) - 1‖ ≤ ε := by
  filter_upwards [ratio_all hH hθ hK ht htK M hε, hfree, hN] with k h hf hn
  exact h (N k) (χ k) (h1 k) hn hf

end QuadraticTwists.Exceptions.Ratio
