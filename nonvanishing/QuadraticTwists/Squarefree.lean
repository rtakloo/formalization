import QuadraticTwists.Projection
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The squarefree transform in §§10, 12 and 28

A divisor of a squarefree modulus is recorded by its bits at the eligible
primes. The input w is the cutoff on divisors, extended by zero. The
transform includes the local factor -p/(p-1) in z. Both indices of the
quadratic form are transformed, including at the logarithmic place.
The identities are exact for arbitrary cutoffs, also for the empty set of primes.
-/
noncomputable section
open Finset
namespace QuadraticTwists.Squarefree

abbrev Block := Bool → Bool → ℝ
abbrev Divisor (ι : Type) := ι → Bool

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def tensor (A : ι → Block) (m d : Divisor ι) := ∏ i, A i (m i) (d i)
def applyTo (A : ι → Block) (w : Divisor ι → ℝ) (m : Divisor ι) :=
  ∑ d, tensor A m d * w d
def form (A : ι → Block) (x y : Divisor ι → ℝ) :=
  ∑ m, ∑ n, x m * y n * tensor A m n

def join (A B : Block) (a b : Bool) := ∑ c, A a c * B c b
def transpose (A : Block) : Block := fun a b => A b a

theorem contract (A B : ι → Block) (x y : Divisor ι) :
    (∑ z, tensor A x z * tensor B z y) =
    tensor (fun i => join (A i) (B i)) x y := by
  unfold tensor join
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun _ _ => (prod_mul_distrib).symm

theorem compose (A B : ι → Block) (w : Divisor ι → ℝ) :
    applyTo A (applyTo B w) = applyTo (fun i => join (A i) (B i)) w := by
  funext m
  unfold applyTo
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul,contract]

theorem dual (B : ι → Block) (w f : Divisor ι → ℝ) :
    (∑ m, applyTo B w m * f m) =
    ∑ d, w d * applyTo (fun i => transpose (B i)) f d := by
  unfold applyTo
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun m _ => ?_
  change tensor B m d * w d * f m = w d * (tensor B m d * f m)
  ring

theorem separable (B : ι → Block) (f : ι → Bool → ℝ) (d : Divisor ι) :
    applyTo B (fun m => ∏ i, f i (m i)) d =
      ∏ i, ∑ j, B i (d i) j * f i j := by
  unfold applyTo tensor
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun _ _ => (prod_mul_distrib).symm

theorem congruence (A B : ι → Block) (u v : Divisor ι → ℝ) :
    form A (applyTo B u) (applyTo B v) =
    form (fun i => join (transpose (B i)) (join (A i) (B i))) u v := by
  have eq (U : ι → Block) (x y : Divisor ι → ℝ) :
      form U x y = ∑ m, x m * applyTo U y m := by
    unfold form applyTo
    simp_rw [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [eq,compose A B,dual,compose,eq]

def diag (d : Bool → ℝ) : Block := fun a b => if a = b then d a else 0
theorem diagonal (d : ι → Bool → ℝ) (w : Divisor ι → ℝ) (m : Divisor ι) :
    applyTo (fun i => diag (d i)) w m = (∏ i, d i (m i)) * w m := by
  unfold applyTo
  rw [sum_eq_single m]
  · simp [tensor,diag]
  · intro n _ h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [show tensor (fun i => diag (d i)) m n = 0 from
      prod_eq_zero (mem_univ i) (by simp [diag,Ne.symm hi]),zero_mul]
  · simp

def inv (p : ℝ) : Block
  | false,false => 1
  | false,true => 2/(p-1)
  | true,false => 0
  | true,true => -p/(p-1)

def V (p : ℝ) : Block
  | false,false => 1
  | false,true => 2/p
  | true,false => 0
  | true,true => 1

def A (p : ℝ) : Block
  | false,false => 1
  | true,true => (p+3)/p^2
  | _,_ => 2/p

def D (p : ℝ) : Block
  | false,false => 0
  | true,true => 3/p^2
  | _,_ => 1/p

def mass (p : ℝ) (b : Bool) := if b then 1/(p-1) else 1
def zz (p : ℝ) (b : Bool) := if b then -p/(p-1) else 1
def logBlock (p : ℝ) : Block
  | false,false => 0
  | true,true => -1/(p-1)^2
  | _,_ => -1/(p-1)

theorem local_V {p : ℝ} (hp : 1 < p) : join (V p) (inv p) = diag (zz p) := by
  funext a b
  have h : p ≠ 0 := by linarith
  have k : p-1 ≠ 0 := by linarith
  cases a <;> cases b <;> simp [join,Fintype.sum_bool,V,inv,diag,zz]
  field_simp
  ring

theorem local_A {p : ℝ} (hp : 1 < p) :
    join (transpose (inv p)) (join (A p) (inv p)) = diag (mass p) := by
  funext a b
  have h : p ≠ 0 := by linarith
  have k : p-1 ≠ 0 := by linarith
  cases a <;> cases b <;> simp [join,Fintype.sum_bool,A,inv,transpose,diag,mass] <;>
    field_simp <;> ring

theorem local_D {p : ℝ} (hp : 1 < p) :
    join (transpose (inv p)) (join (D p) (inv p)) = logBlock p := by
  funext a b
  have h : p ≠ 0 := by linarith
  have k : p-1 ≠ 0 := by linarith
  cases a <;> cases b <;> simp [join,Fintype.sum_bool,D,inv,transpose,logBlock] <;>
    field_simp <;> ring


variable (p : ι → ℝ)
def coeff := applyTo (fun i => inv (p i))
def weight (d : Divisor ι) := ∏ i, mass (p i) (d i)
def H (w : Divisor ι → ℝ) := ∑ d, weight p d * w d
def index (d : Divisor ι) := ∏ i, if d i then p i else 1
def cut (X : ℝ) (d : Divisor ι) : ℝ := if index p d ≤ X then 1 else 0

/-- Recovery of z from the explicitly inverted x. -/
theorem inversion (hp : ∀ i, 1 < p i) (w : Divisor ι → ℝ) (m : Divisor ι) :
    applyTo (fun i => V (p i)) (coeff p w) m = (∏ i, zz (p i) (m i)) * w m := by
  unfold coeff
  rw [compose, show (fun i => join (V (p i)) (inv (p i))) =
      (fun i => diag (zz (p i))) from funext (fun i => local_V (hp i))]
  exact diagonal _ _ _

/-- Polynomial expansion in (12.1), with t_i = χ_i λ_i/√p_i. -/
theorem polynomial (w : Divisor ι → ℝ) (t : ι → ℝ) :
    (∑ m : Divisor ι, coeff p w m * ∏ i, if m i then t i else 1) =
    ∑ d : Divisor ι, w d * ∏ i, if d i then (2-p i*t i)/(p i-1) else 1 := by
  unfold coeff
  rw [dual]
  refine sum_congr rfl fun d _ => congrArg (w d * ·) ?_
  rw [separable _ (fun i b => if b then t i else 1)]
  apply prod_congr rfl
  intro i _
  cases h : d i <;> simp [Fintype.sum_bool,transpose,inv]
  ring

/-- The linear identity of (10.2), allowing arbitrary profile weights. -/
theorem first (hp : ∀ i, 1 < p i) (w : Divisor ι → ℝ) :
    (∑ m : Divisor ι, coeff p w m / index p m) = H p w := by
  have e (m : Divisor ι) : coeff p w m / index p m =
      coeff p w m * ∏ i, if m i then (p i)⁻¹ else 1 := by
    rw [div_eq_mul_inv,index,← prod_inv_distrib]
    congr 1
    apply prod_congr rfl
    intro i _
    split <;> simp
  simp_rw [e]
  rw [polynomial]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_comm]
  unfold weight
  congr 1
  apply prod_congr rfl
  intro i _
  have h : p i ≠ 0 := ne_of_gt (lt_trans zero_lt_one (hp i))
  norm_num [mass,h]

theorem ordinary (hp : ∀ i, 1 < p i) (u v : Divisor ι → ℝ) :
    form (fun i => A (p i)) (coeff p u) (coeff p v) =
    ∑ d, weight p d * u d * v d := by
  unfold coeff
  rw [congruence,show (fun i => join (transpose (inv (p i))) (join (A (p i)) (inv (p i)))) =
      (fun i => diag (mass (p i))) from funext (fun i => local_A (hp i))]
  refine sum_congr rfl fun m _ => ?_
  have eq : (∑ n, u m * v n * tensor (fun i => diag (mass (p i))) m n) =
      u m * applyTo (fun i => diag (mass (p i))) v m := by
    unfold applyTo
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq,diagonal,weight]
  ring

theorem sharp_ordinary (hp : ∀ i, 1 < p i) (X : ℝ) :
    form (fun i => A (p i)) (coeff p (cut p X)) (coeff p (cut p X)) =
      H p (cut p X) := by
  rw [ordinary p hp]
  refine sum_congr rfl fun m _ => ?_
  unfold cut
  split <;> simp

theorem logarithmic (hp : ∀ i, 1 < p i) (u v : Divisor ι → ℝ) (j : ι) :
    form (fun i => if i = j then D (p i) else A (p i)) (coeff p u) (coeff p v) =
      form (fun i => if i = j then logBlock (p i) else diag (mass (p i))) u v := by
  unfold coeff
  rw [congruence]
  congr 1
  funext i
  by_cases h : i = j
  · simp only [if_pos h,local_D (hp i)]
  · simp only [if_neg h,local_A (hp i)]

end QuadraticTwists.Squarefree
