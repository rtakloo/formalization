import QuadraticTwists.TraceForms
import QuadraticTwists.Applications

/-! # Explicit arithmetic mollifiers for a single twist

Sections 10 and 12 of R. Takloo-Bighash, *Quadratic twists of modular and
Hilbert modular forms in a single weight*. Coefficients are fixed functions
of the conductor and length, independently of any success event. The
discrepancies below measure unproved trace estimates.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Finset Filter Topology Real Squarefree
open Instance

def K (J : Instance) := 2 * (J.F.halfWeight : ℝ)
theorem weight_gt (J : Instance) : 1 < K J := by
  have hp : 1 ≤ (J.F.halfWeight : ℝ) := by exact_mod_cast J.F.weight_pos
  unfold K
  linarith

def eigen (F : Population) (i : Fin F.d) (n : ℕ) :=
  (Arithmetic.coeff (F.forms i) n).re / (n : ℝ) ^ (((2:ℝ) * F.halfWeight - 1)/2)

def primes (Y : ℝ) := (range (⌊Y⌋₊ + 1)).filter Nat.Prime

def forbidden (J : Instance) (P : Finset ℕ) :=
  P ∪ ((primes J.D.q).filter fun p => p ∣ J.D.q)
def factor (J : Instance) (P : Finset ℕ) :=
  ∏ p ∈ forbidden J P, (1 - 1 / (p : ℝ))

def alpha (D : Twist) (p : ℕ) := (D.value p).re / √(p : ℝ)
def test (J : Instance) (P : Finset ℕ) (i : Fin J.F.d) :=
  ∏ p ∈ P, (1 - alpha J.D p * eigen J.F i p + alpha J.D p ^ 2)

structure Box where
  J : Instance
  P : Finset ℕ
  X : ℝ

namespace Box

variable (B : Box)
def support := primes B.X \ forbidden B.J B.P
abbrev Place := ↥B.support
def p (j : B.Place) : ℝ := j.val

theorem prime_gt (j : B.Place) : 1 < B.p j := by
  have h := (mem_filter.mp (mem_sdiff.mp j.property).1).2
  unfold p
  exact_mod_cast h.one_lt

def normalizer := H B.p (cut B.p B.X)
theorem normalizer_pos (h : 1 ≤ B.X) : 0 < B.normalizer :=
  h_positive B.p B.prime_gt h

def monomial (m : Divisor B.Place) (i : Fin B.J.F.d) :=
  ∏ j : B.Place, if m j then alpha B.J.D j.val * eigen B.J.F i j.val else 1

def moll (i : Fin B.J.F.d) :=
  test B.J B.P i * mix (sharp B.p B.X) B.monomial i

theorem expansion (i : Fin B.J.F.d) :
    B.moll i = test B.J B.P i * ∑ d : Divisor B.Place, cut B.p B.X d *
      ∏ j : B.Place, if d j then
        (2-B.p j*(alpha B.J.D j.val * eigen B.J.F i j.val))/(B.p j-1) else 1 := by
  exact congrArg (test B.J B.P i * ·)
    (polynomial B.p (cut B.p B.X) (fun j => alpha B.J.D j.val * eigen B.J.F i j.val))

def atom (m : Divisor B.Place) (i : Fin B.J.F.d) :=
  (B.J.X.central i).re * test B.J B.P i * B.monomial m i
def value (i : Fin B.J.F.d) := (B.J.X.central i).re * (B.moll i / (2*B.normalizer))

theorem raw (i : Fin B.J.F.d) :
    B.value i = mix (sharp B.p B.X) B.atom i / (2*B.normalizer) := by
  rw [value,moll,← mul_div_assoc]
  congr 1
  unfold mix atom
  simp_rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def c := factor B.J B.P
def C := log (K B.J * (B.J.D.q : ℝ))

variable (μ : Law B.J.F.d)
def errorOne := err₁ μ B.p B.X B.atom / (2*B.normalizer)
def errorTwo := err₂ μ B.p B.X B.c B.C B.atom / (4*B.normalizer^2)
def logRatio := B.c * logTerm B.p B.X / B.normalizer^2
def sizeRatio := B.c * log (K B.J) / B.normalizer

theorem first_identity (h : 1 ≤ B.X) :
    μ.avg B.value = 1 + B.errorOne μ := by
  unfold Law.avg
  simp_rw [B.raw,← mul_div_assoc]
  rw [← sum_div]
  change μ.avg (mix (sharp B.p B.X) B.atom) / _ = _
  rw [sharp_first μ B.p B.prime_gt,add_div]
  exact congrArg (· + B.errorOne μ) (div_self (mul_ne_zero (by norm_num)
    (B.normalizer_pos h).ne'))

theorem second_identity (h : 1 ≤ B.X) :
    μ.avg (fun i => B.value i ^ 2) =
    B.sizeRatio * (B.C / log (K B.J)) + B.logRatio + B.errorTwo μ := by
  have hl := (Real.log_pos (weight_gt B.J)).ne'
  have hh := (B.normalizer_pos h).ne'
  unfold Law.avg
  simp_rw [B.raw,div_pow,← mul_div_assoc]
  rw [← sum_div]
  change μ.avg (fun i => mix (sharp B.p B.X) B.atom i ^ 2) / _ = _
  rw [sharp_second μ B.p B.prime_gt]
  unfold sizeRatio logRatio errorTwo
  change (4 * B.c * (B.C * B.normalizer + _) + _) / _ = _
  field_simp
  ring

theorem zero (i : Fin B.J.F.d) (h : B.J.X.central i = 0) : B.value i = 0 := by
  simp [value,h]

end Box

def box (J : Instance) (P : Finset ℕ) (a : ℝ) : Box := ⟨J,P,K J ^ a⟩
theorem valid (J : Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a) :
    1 ≤ (box J P a).X := Real.one_le_rpow (weight_gt J).le ha.le

end QuadraticTwists.Arithmetic.Sieve
