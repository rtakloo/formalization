import QuadraticTwists.RankDiagonalLine

/-!
# Growth of the stripped zeta function on a strip

The contour move of the §21.1 diagonal needs a polynomial bound for the
integrand across the strip.  The only input that is not proved here is
the classical one: the regularized zeta function grows polynomially on
each fixed strip.  The dependence on the conductor is proved, by the
coarse bound of §5 on the removed Euler factors, which the inverse power
of the conductor in the Mellin factor cancels.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankZetaGrowth
open Complex Set Finset
open Arithmetic.DiagonalMellin

/-- **Premise.** Polynomial growth of `(s-1)ζ(s)` on each strip of
finite width. -/
def ZetaGrowth : Prop :=
  ∀ a b : ℝ, a < 1 → ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧
    ∀ s : ℂ, s.re ∈ Icc a b → ‖(s-1) * riemannZeta s‖ ≤ C*(1+‖s‖^d)

/-- The Euler factor of the stripped function in the variable of §5. -/
theorem factor_eq {p : ℕ} (hp : Nat.Prime p) (s : ℂ) :
    1 - Complex.exp (-(Real.log p:ℂ)*s) = prime p (s-1) := by
  have hpos : (0:ℝ) < (p:ℝ) := by exact_mod_cast hp.pos
  have hcast : ((p:ℕ):ℂ) = ((p:ℝ):ℂ) := by push_cast; rfl
  have h0 : (((p:ℝ)):ℂ) ≠ 0 := by
    rw [← hcast]; exact Nat.cast_ne_zero.mpr hp.ne_zero
  rw [prime,hcast,Complex.cpow_def_of_ne_zero h0,← Complex.ofReal_log hpos.le]
  ring_nf

/-- **The removed Euler product is at most a power of the conductor.** -/
theorem euler_bound (q : ℕ) (hq : 0 < q) {m : ℕ} (hm : 0 < m) {s : ℂ}
    (hs : -(m:ℝ) ≤ (s-1).re) :
    ‖∏ p ∈ q.primeFactors, (1 - Complex.exp (-(Real.log p:ℂ)*s))‖ ≤ (q:ℝ)^m := by
  rw [Finset.prod_congr rfl (fun p hp => factor_eq (Nat.mem_primeFactors.mp hp).1 s),
    norm_prod]
  apply le_trans (prod_le_prod (fun _ _ => norm_nonneg _)
    (fun p hp => prime_bound (Nat.mem_primeFactors.mp hp).1 hm (s-1) hs))
  rw [Finset.prod_pow,← Nat.cast_prod]
  exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr
    (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q))) m

/-- **The stripped zeta function grows polynomially on each strip**, with
the conductor entering through a fixed power. -/
theorem incomplete_growth (H : ZetaGrowth) (q : ℕ) (hq : 0 < q) {a b : ℝ} (ha : a < 1)
    {m : ℕ} (hm : 0 < m) (hma : -(m:ℝ) ≤ a - 1) :
    ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧ ∀ s : ℂ, s.re ∈ Icc a b →
      ‖(s-1) * DiffTrace.incomplete q s‖ ≤ C*(q:ℝ)^m*(1+‖s‖^d) := by
  obtain ⟨C,d,hC,hb⟩ := H a b ha
  refine ⟨C,d,hC,fun s hs => ?_⟩
  have hre : -(m:ℝ) ≤ (s-1).re := by
    rw [Complex.sub_re,Complex.one_re]
    linarith [hs.1]
  have hq' : (0:ℝ) ≤ (q:ℝ)^m := by positivity
  calc ‖(s-1) * DiffTrace.incomplete q s‖
      = ‖(s-1) * riemannZeta s‖ *
        ‖∏ p ∈ q.primeFactors, (1 - Complex.exp (-(Real.log p:ℂ)*s))‖ := by
        rw [DiffTrace.incomplete,← norm_mul]
        congr 1
        ring
    _ ≤ (C*(1+‖s‖^d)) * (q:ℝ)^m :=
        mul_le_mul (hb s hs) (euler_bound q hq hm hre) (norm_nonneg _)
          (by positivity)
    _ = C*(q:ℝ)^m*(1+‖s‖^d) := by ring

end QuadraticTwists.Arithmetic.RankZetaGrowth
