import HilbertWWFixedSieve
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! §26, lines 5952–5957 and 5973–5974. The finite polynomial after removal
of the good zeta factors, for either special cell. The local scalar
q^(-r/2) is written as division by the square root of q^r. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped Classical

def ttMellinSum (q : ℝ) (r : ℕ) (s : ℂ) : ℂ :=
  ∑ j ∈ range (r+1), Complex.exp ((-(j:ℂ) * Real.log q) * s)

theorem tt_mellin_sum_zero (q : ℝ) (r : ℕ) :
    ttMellinSum q r 0 = (r:ℂ)+1 := by
  simp [ttMellinSum]

theorem tt_mellin_sum_deriv (q : ℝ) (r : ℕ) :
    HasDerivAt (ttMellinSum q r)
      (-(r:ℂ) * Real.log q / 2 * ((r:ℂ)+1)) 0 := by
  induction r with
  | zero =>
    rw [show ttMellinSum q 0 = (fun _ => 1) by funext s; simp [ttMellinSum]]
    simpa using (hasDerivAt_const (0:ℂ) (1:ℂ))
  | succ r ih =>
    let a : ℂ := -((r+1:ℕ):ℂ) * Real.log q
    have he : HasDerivAt (fun s : ℂ => Complex.exp (a*s)) a 0 := by
      simpa using ((hasDerivAt_id' (0:ℂ)).const_mul a).cexp
    rw [show ttMellinSum q (r+1) =
      (fun s => ttMellinSum q r s + Complex.exp (a*s)) by
        funext s; unfold ttMellinSum; rw [sum_range_succ]]
    convert ih.add he using 1
    unfold a
    push_cast
    ring

def ttMellinFactor (q : ℝ) (r : ℕ) (s : ℂ) : ℂ :=
  ttMellinSum q r s / Real.sqrt (q^r)

theorem tt_mellin_factor_deriv (q : ℝ) (r : ℕ) :
    HasDerivAt (ttMellinFactor q r)
      (-(Real.log (q^r) : ℂ)/2 * ttMellinFactor q r 0) 0 := by
  unfold ttMellinFactor
  rw [tt_mellin_sum_zero, Real.log_pow]
  convert (tt_mellin_sum_deriv q r).div_const (Real.sqrt (q^r) : ℂ) using 1
  push_cast
  ring

theorem tt_mellin_product_deriv {α : Type} (t : Finset α) (p : α → ℝ)
    (hp : ∀ j, 0 < p j) (r : α → ℕ) :
    HasDerivAt (fun s => ∏ j ∈ t, ttMellinFactor (p j) (r j) s)
      (-(Real.log (∏ j ∈ t, p j ^ r j) : ℂ)/2 *
        ∏ j ∈ t, ttMellinFactor (p j) (r j) 0) 0 := by
  induction t using Finset.induction_on with
  | empty => simpa using (hasDerivAt_const (0:ℂ) (1:ℂ))
  | @insert j t hj ih =>
    simp only [prod_insert hj, Real.log_mul (pow_pos (hp j) (r j)).ne'
      (prod_pos (s:=t) (fun k _ => pow_pos (hp k) (r k))).ne', Complex.ofReal_add]
    convert (tt_mellin_factor_deriv (p j) (r j)).mul ih using 1
    ring

variable {F : Type} [Field F] [NumberField F]
local notation "I" => Ideal (𝓞 F)
variable {S : Set (Ideal (𝓞 F))} {X : ℝ}

def ttDivisorMellin (S : Set I) (X : ℝ) (a : I) (s : ℂ) : ℂ :=
  ∏ q : Places S X, ttMellinFactor (normP q) (heckeExponents a q) s

theorem tt_divisor_mellin_zero {a : I} (ha : a ∈ awayIdeals S X) :
    ttDivisorMellin S X a 0 =
      ((tau (heckeExponents (S:=S) (K:=X) a) / Real.sqrt (Ideal.absNorm a)) : ℝ) := by
  let r := heckeExponents (S:=S) (K:=X) a
  have hp (q : Places S X) : 0 < normP q := lt_of_lt_of_le (by norm_num) (normP_lower q)
  have hs (t : Finset (Places S X)) :
      ∏ q ∈ t, Real.sqrt (normP q ^ r q) = Real.sqrt (∏ q ∈ t, normP q ^ r q) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert q t h ih =>
      rw [prod_insert h,prod_insert h,ih,Real.sqrt_mul (pow_pos (hp q) (r q)).le]
  have hn : (Ideal.absNorm a : ℝ) = ∏ q, normP q ^ r q :=
    (congrArg (fun b : I => (Ideal.absNorm b : ℝ)) (ww_away_index ha)).symm.trans (norm_index r)
  rw [hn,← hs]
  simp only [ttDivisorMellin,ttMellinFactor,tt_mellin_sum_zero,prod_div_distrib,
    tau,Complex.ofReal_div,Complex.ofReal_prod,Complex.ofReal_add,Complex.ofReal_natCast,
    Complex.ofReal_one,r]

theorem tt_divisor_mellin_ne_zero {a : I} (ha : a ∈ awayIdeals S X) :
    ttDivisorMellin S X a 0 ≠ 0 := by
  have hn := mt Ideal.absNorm_eq_zero_iff.mp ((awayIdeals_mem _).mp ha).1
  rw [tt_divisor_mellin_zero ha,Complex.ofReal_ne_zero]
  exact (div_pos (prod_pos (fun q _ => by positivity)) (Real.sqrt_pos.mpr (by positivity))).ne'

theorem tt_divisor_mellin_deriv {a : I} (ha : a ∈ awayIdeals S X) :
    HasDerivAt (ttDivisorMellin S X a)
      (-(Real.log (Ideal.absNorm a) : ℂ)/2 * ttDivisorMellin S X a 0) 0 := by
  have h := tt_mellin_product_deriv univ normP
    (fun q => lt_of_lt_of_le (by norm_num) (normP_lower q))
    (heckeExponents (S:=S) (K:=X) a)
  rw [← size,← norm_index,ww_away_index ha] at h
  exact h

theorem tt_divisor_mellin_logderiv {a : I} (ha : a ∈ awayIdeals S X) :
    logDeriv (ttDivisorMellin S X a) 0 = -(Real.log (Ideal.absNorm a) : ℂ)/2 := by
  rw [logDeriv_apply,(tt_divisor_mellin_deriv ha).deriv,
    mul_div_cancel_right₀ _ (tt_divisor_mellin_ne_zero ha)]

theorem tt_divisor_mellin_unit (S : Set I) (X : ℝ) :
    ttDivisorMellin S X 1 = (fun _ => 1) ∧ HasDerivAt (ttDivisorMellin S X 1) 0 0 := by
  have he : ttDivisorMellin S X 1 = (fun _ => 1) := by
    funext s
    have hz (w : FinitePlace F) : localExponent 1 w = 0 := by
      by_contra hh
      have hd := (Associates.count_ne_zero_iff_dvd (one_ne_zero : (1:I) ≠ 0)
        w.maximalIdeal.irreducible).mp hh
      exact w.maximalIdeal.irreducible.not_isUnit (isUnit_of_dvd_one hd)
    simp only [ttDivisorMellin,heckeExponents,hz]
    simp [ttMellinFactor,ttMellinSum]
  rw [he]
  exact ⟨rfl,hasDerivAt_const _ _⟩

end QuadraticTwists.Hilbert.Hecke
