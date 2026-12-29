import HilbertDiagonal

/-! §28. Expand products without collecting like terms. The divisor-weighted
absolute coefficient sum is multiplicative in this representation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset QuadraticTwists.Typical QuadraticTwists.Hilbert.Primes

structure Form (P : Type) where
  Idx : Type
  [finite : Fintype Idx]
  coef : Idx → ℝ
  deg : Idx → P → ℕ

attribute [instance] Form.finite

variable {P : Type} [Fintype P]
def value (F : Form P) (x : P → ℝ) := ∑ i, F.coef i * basis (F.deg i) x
def tau (a : P → ℕ) : ℝ := ∏ j, ((a j:ℝ)+1)
def budget (F : Form P) := ∑ i, |F.coef i| * tau (F.deg i)

abbrev Choices (a b : P → ℕ) := ∀ j, Fin (min (a j) (b j) + 1)
def contract (a b : P → ℕ) (d : Choices a b) (j : P) :=
  (a j - (d j).val) + (b j - (d j).val)

theorem at_two (k : ℕ) : U k 2 = (k:ℝ)+1 := by
  induction k using Nat.twoStepInduction with
  | zero => simp [U]
  | one => norm_num [U]
  | more k h₀ h₁ => rw [U,h₁,h₀]; push_cast; ring

theorem divisor_value (a : P → ℕ) : basis a (fun _ => 2) = tau a := by
  simp only [basis,tau,at_two]

variable [DecidableEq P]
theorem basis_mul (a b : P → ℕ) (x : P → ℝ) :
    basis a x * basis b x = ∑ d : Choices a b, basis (contract a b d) x := by
  classical
  unfold basis
  rw [← prod_mul_distrib]
  simp_rw [U_product]
  exact Fintype.prod_sum (fun j (k : Fin (min (a j) (b j)+1)) =>
    U ((a j-k.val)+(b j-k.val)) (x j))

theorem divisor_mass (a b : P → ℕ) :
    ∑ d : Choices a b, tau (contract a b d) = tau a * tau b := by
  simpa only [divisor_value] using (basis_mul a b (fun _ => 2)).symm

def mul (F G : Form P) : Form P where
  Idx := Σ i : F.Idx × G.Idx, Choices (F.deg i.1) (G.deg i.2)
  coef i := F.coef i.1.1 * G.coef i.1.2
  deg i := contract (F.deg i.1.1) (G.deg i.1.2) i.2

theorem value_mul (F G : Form P) (x : P → ℝ) :
    value (mul F G) x = value F x * value G x := by
  unfold value mul
  rw [Fintype.sum_sigma, Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  dsimp only
  rw [← mul_sum,← basis_mul]
  ring

theorem budget_mul (F G : Form P) :
    budget (mul F G) = budget F * budget G := by
  unfold budget mul
  rw [Fintype.sum_sigma,Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  dsimp only
  rw [← mul_sum,divisor_mass,abs_mul]
  ring

omit [DecidableEq P] in
theorem absolute_sum (F : Form P) : ∑ i, |F.coef i| ≤ budget F := by
  refine sum_le_sum fun i _ => le_mul_of_one_le_right (abs_nonneg _) ?_
  unfold tau
  simpa using (prod_le_prod (s := (univ : Finset P)) (f := fun _ => (1:ℝ)) (g := fun j => ((F.deg i j:ℝ)+1)) (fun _ _ => zero_le_one) (fun _ _ => by simp))

def size (p : P → ℝ) (a : P → ℕ) := ∏ j, p j ^ a j
def Supported (p : P → ℝ) (F : Form P) (X : ℝ) :=
  ∀ i, F.coef i ≠ 0 → size p (F.deg i) ≤ X

omit [DecidableEq P] in
theorem size_contract (p : P → ℝ) (hp : ∀ j, 1 ≤ p j) (a b : P → ℕ)
    (d : Choices a b) : size p (contract a b d) ≤ size p a * size p b := by
  unfold size
  rw [← prod_mul_distrib]
  refine prod_le_prod (fun j _ => pow_nonneg (zero_le_one.trans (hp j)) _) fun j _ => ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (hp j) (by unfold contract; omega)

theorem support_mul {p : P → ℝ} (hp : ∀ j, 1 ≤ p j) {F G : Form P} {X Y : ℝ}
    (hf : Supported p F X) (hg : Supported p G Y) : Supported p (mul F G) (X*Y) := by
  rintro ⟨⟨i,j⟩,d⟩ h
  change F.coef i * G.coef j ≠ 0 at h
  have hn (a : P → ℕ) : 0 ≤ size p a :=
    prod_nonneg fun l _ => pow_nonneg (zero_le_one.trans (hp l)) _
  have h₁ := hf i (left_ne_zero_of_mul h)
  exact (size_contract p hp (F.deg i) (G.deg j) d).trans
    (mul_le_mul h₁ (hg j (right_ne_zero_of_mul h)) (hn _) ((hn _).trans h₁))

end QuadraticTwists.Hilbert.Hecke
