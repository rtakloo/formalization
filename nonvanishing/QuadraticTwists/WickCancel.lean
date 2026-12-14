import QuadraticTwists.SlopeDecay

/-! # Cancellation at a short prime after summing both divisor bits (§16) -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Offset
open Finset Real Sieve HarmonicBox SharpDiagonal Squarefree
open scoped Classical

def vacuum (r : ℕ) : ℝ := if r = 0 then 1 else 0

def strip (p x : ℝ) (v : ℕ → ℝ) (r : ℕ) :=
  (p+1)*v r - p*x*nextRow v r

def total (M : Block) := ∑ a, ∑ b, M a b

variable {A : Box} (j : A.Place)

def residual (v : ℕ → ℝ) :=
  let R := strip (A.p j) (alpha A.J.D j.val)
  fun r => R (R v) r / (A.p j * (A.p j - 1))

theorem strip_comm (p x : ℝ) (v : ℕ → ℝ) :
    strip p x (nextRow v) = nextRow (strip p x v) := by
  funext r
  cases r <;> simp [strip,nextRow]; ring

theorem residual_comm (v : ℕ → ℝ) :
    residual j (nextRow v) = nextRow (residual j v) := by
  funext r
  simp only [residual,strip_comm]
  cases r <;> simp [nextRow]; ring

theorem residual_initial : residual j (initial A j) = vacuum := by
  let x := alpha A.J.D j.val
  let p := A.p j
  have hp : 1 < p := A.prime_gt j
  have hp0 : 0 < p := by linarith
  have he : p*x^2 = 1 := by
    rw [show x^2 = 1/p from alpha_support A j,mul_one_div,div_self hp0.ne']
  have h1 : strip p x (initial A j) = fun r => (p-1)*x^r := by
    funext r
    change strip p x (fun k => x^k*((k:ℝ)+1)) r = _
    cases r with
    | zero =>
      norm_num [strip,nextRow]
      linear_combination -2*he
    | succ n =>
      simp [strip,nextRow,pow_succ]
      linear_combination -(x^n*x*((n:ℝ)+3))*he
  funext r
  change strip p x (strip p x (initial A j)) r / (p*(p-1)) = _
  have := sub_pos.mpr hp
  rw [h1,div_eq_iff (by positivity : p*(p-1) ≠ 0)]
  cases r with
  | zero =>
    norm_num [vacuum,strip,nextRow]
    linear_combination -(p-1)*he
  | succ n =>
    simp [vacuum,strip,nextRow,pow_succ]
    linear_combination -(p-1)*x^n*x*he

theorem total_changed (g : A.Place → ℕ → ℝ) :
    total (changed A g j) = residual j (g j) 0 * (1/(A.p j-1)+1) := by
  let p := A.p j
  let x := alpha A.J.D j.val
  have hp : 1 < p := A.prime_gt j
  have hp0 : 0 < p := by linarith
  have h1 := sub_pos.mpr hp
  change total (join (transpose (inv p)) (join (block x (g j)) (inv p))) =
    strip p x (strip p x (g j)) 0 / (p*(p-1)) * (1/(p-1)+1)
  norm_num [total,Fintype.sum_bool,join,transpose,inv,block,strip,nextRow]
  field_simp
  ring

theorem vacuum_factors (A : Box) : Factors A univ (fun n => if n = 1 then 1 else 0) 1
    (fun _ => vacuum) := by
  intro e
  by_cases h : ∀ i, e i = 0
  · simp [num,h,vacuum]
  push_neg at h
  obtain ⟨i,hi⟩ := h
  have hd : i.val ∣ num A univ e :=
    (dvd_pow_self _ hi).trans (dvd_prod_of_mem _ (mem_univ i))
  have hn : num A univ e ≠ 1 := fun he =>
    (in_support A _ i.property).ne_one (Nat.eq_one_of_dvd_one (he ▸ hd))
  dsimp only
  rw [if_neg hn,prod_eq_zero (mem_univ i) (by simp [vacuum,hi]),mul_zero]

end QuadraticTwists.Arithmetic.Joint.Offset
