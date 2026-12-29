import HilbertHecke

/-! §28. The polynomial factor (1+S/J)^J in the Hecke basis. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset QuadraticTwists.Typical QuadraticTwists.Hilbert.Primes
variable {P : Type} [Fintype P] [DecidableEq P]

def unitForm (P : Type) : Form P where
  Idx := Unit
  coef _ := 1
  deg _ _ := 0

def power (F : Form P) : ℕ → Form P
  | 0 => unitForm P
  | n+1 => mul (power F n) F

theorem power_value (F : Form P) (x : P → ℝ) (n : ℕ) :
    value (power F n) x = value F x ^ n := by
  induction n with
  | zero => simp [power,unitForm,value,basis,U]
  | succ n ih => rw [power,value_mul,ih,pow_succ]

theorem power_budget (F : Form P) (n : ℕ) :
    budget (power F n) = budget F ^ n := by
  induction n with
  | zero => simp [power,unitForm,budget,tau]
  | succ n ih => rw [power,budget_mul,ih,pow_succ]

theorem power_support {p : P → ℝ} (hp : ∀ j, 1 ≤ p j) {F : Form P} {X : ℝ}
    (hf : Supported p F X) (n : ℕ) : Supported p (power F n) (X^n) := by
  induction n with
  | zero => simp [power,unitForm,Supported,size]
  | succ n ih => rw [power,pow_succ]; exact support_mul hp ih hf

def single (j : P) (k : P) : ℕ := if k = j then 1 else 0

theorem single_value (j : P) (x : P → ℝ) : basis (single j) x = x j := by
  unfold basis
  rw [prod_eq_single_of_mem j (mem_univ j)]
  · simp [single,U]
  intro k _ hk
  simp [single,hk,U]

theorem single_size (j : P) (p : P → ℝ) : size p (single j) = p j := by
  unfold size
  rw [prod_eq_single_of_mem j (mem_univ j)]
  · simp [single]
  intro k _ hk
  simp [single,hk]

def linear (r : Finset P) (a : P → ℝ) (J : ℕ) : Form P where
  Idx := Option (↥r)
  coef := fun i => match i with
    | none => 1
    | some j => a j / J
  deg := fun i => match i with
    | none => fun _ => 0
    | some j => single j

theorem linear_value (r : Finset P) (a x : P → ℝ) (J : ℕ) :
    value (linear r a J) x = 1 + (∑ j ∈ r, a j*x j)/J := by
  unfold value linear
  rw [Fintype.sum_option,Finset.sum_div,← sum_coe_sort r]
  simp only [single_value,show basis (fun _ : P => 0) x = 1 by simp [basis,U],one_mul]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem linear_budget (r : Finset P) (a : P → ℝ) (J : ℕ) :
    budget (linear r a J) = 1 + (2/J)*∑ j ∈ r, |a j| := by
  have h (j : P) : tau (single j) = 2 := by
    rw [← divisor_value,single_value]
  unfold budget linear
  rw [Fintype.sum_option,mul_sum,← sum_coe_sort r]
  simp only [h,show tau (fun _ : P => 0) = 1 by simp [tau],abs_one,one_mul]
  congr 1
  exact sum_congr rfl fun i _ => by
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg J : (0:ℝ) ≤ J)]
    ring

theorem linear_support (r : Finset P) (a p : P → ℝ) (J : ℕ) {Y : ℝ}
    (hy : 1 ≤ Y) (hp : ∀ j ∈ r, p j ≤ Y) : Supported p (linear r a J) Y := by
  intro i _
  change Option (↥r) at i
  cases i with
  | none => simpa [linear,size] using hy
  | some j => simpa [linear,single_size] using hp j j.property

end QuadraticTwists.Hilbert.Hecke
