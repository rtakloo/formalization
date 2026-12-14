import QuadraticTwists.LogForm
import QuadraticTwists.Finite

/-! # Exact finite trace algebra for the sharp mollifier in §§10 and 12

For any input law and atom functions the two residuals are *defined*
entry by entry. No asymptotics are needed for the two identities. In
particular a trace error estimate has to control these actual residuals.
-/
noncomputable section
open Finset Real
namespace QuadraticTwists.Squarefree
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

def sharp (p : ι → ℝ) (X : ℝ) := coeff p (cut p X)
def logTerm (p : ι → ℝ) (X : ℝ) := ∑ j,
  log (p j) * ((2/(p j-1)+1/(p j-1)^2) * slice p j X)
def kernel (p : ι → ℝ) (C : ℝ) (m l : Divisor ι) :=
  C * tensor (fun i => A (p i)) m l -
    ∑ j, log (p j) * tensor (fun i => if i = j then D (p i) else A (p i)) m l

theorem quadratic (p : ι → ℝ) (hp : ∀ i, 1 < p i) (X C : ℝ) :
    (∑ m, ∑ l, sharp p X m * sharp p X l * kernel p C m l) =
      C * H p (cut p X) + logTerm p X := by
  let x := sharp p X
  let AJ := fun j i => if i = j then D (p i) else A (p i)
  have he (m l : Divisor ι) :
      x m * x l * kernel p C m l =
        C * (x m * x l * tensor (fun i => A (p i)) m l) -
          ∑ j, log (p j) * (x m * x l * tensor (AJ j) m l) := by
    rw [kernel,mul_sub,mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun j _ => by dsimp [AJ]; ring
  change (∑ m, ∑ l, x m * x l * kernel p C m l) = _
  simp_rw [he, sum_sub_distrib, ← mul_sum]
  have h1 : form (fun i => A (p i)) x x = _ := sharp_ordinary p hp X
  unfold form at h1
  rw [h1,sub_eq_add_neg]
  congr 1
  unfold logTerm
  simp_rw [show ∀ j, (2/(p j-1)+1/(p j-1)^2) * slice p j X =
        -form (AJ j) x x from fun j => (signed_slice p hp j X).symm, form,
        mul_neg, sum_neg_distrib, mul_sum]
  congr 1
  rw [sum_comm (s := (univ : Finset ι))]
  exact sum_congr rfl fun _ _ => sum_comm

variable (μ : Law n)
def mix (x : Divisor ι → ℝ) (F : Divisor ι → Fin n → ℝ) (i : Fin n) :=
  ∑ m, x m * F m i

theorem trace_linear (x : Divisor ι → ℝ) (F : Divisor ι → Fin n → ℝ) :
    μ.avg (mix x F) = ∑ m, x m * μ.avg (F m) := by
  unfold Law.avg mix
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem trace_bilinear (x y : Divisor ι → ℝ) (F G : Divisor ι → Fin n → ℝ) :
    μ.avg (fun i => mix x F i * mix y G i) =
    ∑ m, ∑ l, x m * y l * μ.avg (fun i => F m i * G l i) := by
  unfold Law.avg mix
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Weighted first-moment discrepancy, before taking absolute values. -/
def err₁ (p : ι → ℝ) (X : ℝ) (F : Divisor ι → Fin n → ℝ) :=
  ∑ m, sharp p X m * (μ.avg (F m) - 2 / index p m)

/-- Discrepancy from the ordinary and log tensor terms. With extra local
test primes this also absorbs the bounded log-functional at those primes. -/
def err₂ (p : ι → ℝ) (X c C : ℝ) (F : Divisor ι → Fin n → ℝ) :=
  ∑ m, ∑ l, sharp p X m * sharp p X l *
    (μ.avg (fun i => F m i * F l i) - 4*c*kernel p C m l)

theorem sharp_first (p : ι → ℝ) (hp : ∀ i, 1 < p i) (X : ℝ) (F : Divisor ι → Fin n → ℝ) :
    μ.avg (mix (sharp p X) F) = 2 * H p (cut p X) + err₁ μ p X F := by
  rw [trace_linear,err₁]
  have hl : (∑ m, sharp p X m * (2 / index p m)) = 2 * H p (cut p X) := by
    rw [← first p hp, mul_sum]
    exact sum_congr rfl fun _ _ => by unfold sharp; ring
  simp_rw [mul_sub,sum_sub_distrib]
  rw [hl]
  ring

theorem sharp_second (p : ι → ℝ) (hp : ∀ i, 1 < p i) (X c C : ℝ)
    (F : Divisor ι → Fin n → ℝ) :
    μ.avg (fun i => mix (sharp p X) F i ^ 2) =
    4*c*(C * H p (cut p X) + logTerm p X) + err₂ μ p X c C F := by
  simp only [sq]
  rw [trace_bilinear,err₂]
  have hl : (∑ m, ∑ l, sharp p X m * sharp p X l * (4*c * kernel p C m l)) =
      4*c*(C * H p (cut p X) + logTerm p X) := by
    rw [← quadratic p hp X C]
    simp_rw [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp_rw [mul_sub,sum_sub_distrib]
  rw [hl]
  ring

theorem h_positive (p : ι → ℝ) (hp : ∀ i, 1 < p i) {X : ℝ} (hX : 1 ≤ X) :
    0 < H p (cut p X) := by
  have h (d : Divisor ι) : 0 < weight p d := by
    refine prod_pos fun i _ => ?_
    unfold mass
    split
    · exact one_div_pos.mpr (sub_pos.mpr (hp i))
    · exact one_pos
  refine sum_pos' (fun m _ => mul_nonneg (h m).le ?_) ⟨fun _ => false,mem_univ _,?_⟩
  · unfold cut
    split <;> norm_num
  · simp [cut,index,hX,weight,mass]

end QuadraticTwists.Squarefree
