import HilbertArithmetic

/-! §28. Recover the paper's Möbius inversion from the tensor rows.
The summation variable d is the product ab, so b is d minus a. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset QuadraticTwists.Squarefree
open scoped Classical
variable {P : Type} [Fintype P]

def mob (a : Divisor P) := ∏ q, if a q then (-1:ℝ) else 1
def divisors (a : Divisor P) := ∏ q, if a q then (2:ℝ) else 1
def phi (p : P → ℝ) (a : Divisor P) := ∏ q, if a q then p q - 1 else 1
def rest (a d : Divisor P) : Divisor P := fun q => d q && !a q
def submask (a d : Divisor P) := ∀ q, a q = true → d q = true
def zValue (p : P → ℝ) (w : Divisor P → ℝ) (d : Divisor P) :=
  mob d * index p d / phi p d * w d

def xValue [DecidableEq P] (p : P → ℝ) (w : Divisor P → ℝ) (a : Divisor P) :=
  ∑ d ∈ univ.filter (submask a),
    mob (rest a d) * (divisors (rest a d) / index p (rest a d)) * zValue p w d

theorem row_product {p : P → ℝ} (hp : ∀ q, 1 < p q) (a d : Divisor P)
    (h : submask a d) :
    tensor (fun q => Squarefree.inv (p q)) a d =
    mob (rest a d) * (divisors (rest a d) / index p (rest a d)) *
      (mob d * index p d / phi p d) := by
  unfold tensor mob divisors index phi
  simp only [← prod_mul_distrib,← prod_div_distrib]
  refine prod_congr rfl fun q _ => ?_
  have hg := h q
  have hp' : 0 < p q := zero_lt_one.trans (hp q)
  have hn : 0 < p q-1 := sub_pos.mpr (hp q)
  cases ha : a q <;> cases hd : d q <;> simp [ha,hd,rest,Squarefree.inv] at hg ⊢
  all_goals field_simp
  all_goals ring

theorem coeff_mobius [DecidableEq P] {p : P → ℝ} (hp : ∀ q, 1 < p q)
    (w : Divisor P → ℝ) (a : Divisor P) : coeff p w a = xValue p w a := by
  unfold coeff applyTo xValue
  rw [sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : submask a d
  · rw [if_pos h,row_product hp a d h,zValue]; ring
  rw [if_neg h]
  unfold submask at h
  push_neg at h
  obtain ⟨q,hq,hd⟩ := h
  unfold tensor
  rw [prod_eq_zero (mem_univ q) (by simp [hq,hd,Squarefree.inv]),zero_mul]

end QuadraticTwists.Hilbert.Hecke
