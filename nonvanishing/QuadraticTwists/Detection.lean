import QuadraticTwists.TraceForms

/-!
# Detection at one or two primes, §14

The product in 'detector' is m⁻¹ times the sum of the common divisors.
We work in the full Boolean divisor cube, allowing the test primes to
exceed X. The weighted toggle identity treats the factors p/(p-1)
and the exclusion of p from the reduced cutoff at the same time.
-/
noncomputable section
open Finset Real
namespace QuadraticTwists.Detection
open Squarefree Projection
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (p : ι → ℝ)
def bit (j : ι) (d : Divisor ι) : ℝ := if d j then p j else 0
def S (X : ℝ) (f : Divisor ι → ℝ) :=
  ∑ d, weight p d * cut p X d * f d
def Z (X : ℝ) := S p X (fun _ => 1)
def detector (X : ℝ) (t : Divisor ι) :=
  ∑ m : Divisor ι, sharp p X m *
    ∏ i, if m i then (1+(if t i then p i else 0))/p i else 1
def response (X : ℝ) (t : Divisor ι) :=
  S p X (fun d => ∏ i, if t i then 1-bit p i d else 1)

theorem transform (hp : ∀ i, 1 < p i) (X : ℝ) (t : Divisor ι) :
    detector p X t = response p X t := by
  unfold detector sharp response S
  rw [polynomial p _ (fun i => (1+(if t i then p i else 0))/p i)]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_comm (weight p d),mul_assoc,weight,← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  have hi : p i ≠ 0 := by linarith [hp i]
  have hj : p i - 1 ≠ 0 := by linarith [hp i]
  cases ht : t i <;> cases hd : d i <;> simp [bit,ht,hd,mass,hi] <;> field_simp <;> ring

def single (j : ι) : Divisor ι := fun i => decide (i = j)
def two (j k : ι) : Divisor ι := fun i => decide (i = j ∨ i = k)

theorem at_one (hp : ∀ i, 1 < p i) (X : ℝ) (j : ι) :
    detector p X (single j) = Z p X - S p X (bit p j) := by
  rw [transform p hp]
  unfold response Z S
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  simp [single,mul_sub]

theorem at_two (hp : ∀ i, 1 < p i) (X : ℝ) {j k : ι} (hj : j ≠ k) :
    detector p X (two j k) = Z p X - S p X (bit p j) - S p X (bit p k) +
      S p X (fun d => bit p j d * bit p k d) := by
  rw [transform p hp]
  unfold response Z S
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  have h (i : ι) : (if two j k i then 1-bit p i d else 1) =
      (if single j i then 1-bit p i d else 1) *
      (if single k i then 1-bit p i d else 1) := by
    by_cases hi : i = j
    · simp [hi,two,single,hj]
    · simp [hi,two,single]
  simp_rw [h,prod_mul_distrib]
  simp [single]
  ring

def included (j : ι) (X : ℝ) (f : Divisor ι → ℝ) :=
  S p X (fun d => if d j then f d else 0)

theorem remove (j : ι) (hj : 1 < p j) (X : ℝ)
    (f : Divisor ι → ℝ) (hf : ∀ d, f (flipAt j d) = f d) :
    (p j - 1)*included p j X f = S p (X/p j) f - included p j (X/p j) f := by
  have hp : 0 < p j := by linarith
  have h1 : p j-1 ≠ 0 := by linarith
  unfold included S
  rw [mul_sum,← sum_sub_distrib,← flip_sum j]
  refine sum_congr rfl fun d _ => ?_
  dsimp only
  rw [hf]
  cases h : d j
  case true => simp [flipAt,h]
  have hIdx : index p (flipAt j d) = p j * index p d := by
    unfold index
    rw [← mul_prod_erase _ _ (mem_univ j)]
    conv_rhs => rhs; rw [← mul_prod_erase _ _ (mem_univ j)]
    simp only [flipAt,h,if_true,Bool.not_false,if_false,Bool.false_eq_true,one_mul]
    congr 1
    exact prod_congr rfl fun i hi => by simp [(mem_erase.mp hi).1]
  have hW : (p j - 1) * weight p (flipAt j d) = weight p d := by
    unfold weight
    conv_lhs => rhs; rw [← mul_prod_erase _ _ (mem_univ j)]
    rw [← mul_prod_erase univ (fun i => mass (p i) (d i)) (mem_univ j)]
    rw [← mul_assoc]
    have he : (p j - 1)*mass (p j) (flipAt j d j) = mass (p j) (d j) := by
      simp [flipAt,h,mass,h1]
    rw [he]
    congr 1
    exact prod_congr rfl fun i hi => by simp [flipAt,(mem_erase.mp hi).1]
  have hC : cut p X (flipAt j d) = cut p (X/p j) d := by
    unfold cut
    simp only [hIdx,le_div_iff₀ hp,mul_comm (p j)]
  rw [hC,← mul_assoc,← mul_assoc,hW]
  simp [flipAt,h]

theorem order_sum (hp : ∀ i, 1 < p i) {X Y : ℝ} (h : X ≤ Y)
    (f g : Divisor ι → ℝ) (hf : ∀ d, 0 ≤ f d) (hg : ∀ d, f d ≤ g d) :
    S p X f ≤ S p Y g := by
  unfold S
  refine sum_le_sum fun d _ => ?_
  have h0 : 0 ≤ weight p d := by
    refine prod_nonneg fun i _ => ?_
    unfold mass
    split
    · exact div_nonneg zero_le_one (sub_nonneg.mpr (hp i).le)
    · norm_num
  unfold cut
  by_cases e : index p d ≤ X
  · rw [if_pos e,if_pos (e.trans h)]
    exact mul_le_mul_of_nonneg_left (hg d) (by positivity)
  · rw [if_neg e,mul_zero,zero_mul]
    split
    · exact mul_nonneg (by positivity) ((hf d).trans (hg d))
    · simp

theorem positive_sum (hp : ∀ i, 1 < p i) (Y : ℝ) {f : Divisor ι → ℝ} (hf : ∀ d, 0 ≤ f d) :
    0 ≤ S p Y f := by
  simpa [S] using order_sum p hp (le_refl Y) (fun _ => 0) f (by simp) hf

theorem weighted_shift (hp : ∀ i, 1 < p i) (j : ι) {X : ℝ} (hX : 0 ≤ X)
    (f : Divisor ι → ℝ) (hf : ∀ d, f (flipAt j d) = f d) (h : ∀ d, 0 ≤ f d) :
    |S p X (fun d => bit p j d * f d) - S p (X/p j) f| ≤ S p X f / (p j - 1) := by
  have eq : S p X (fun d => bit p j d * f d) = p j * included p j X f := by
    unfold included S
    rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    dsimp only [bit]
    split <;> ring
  have hl : X/p j ≤ X := div_le_self hX (hp j).le
  have h0 : 0 ≤ included p j (X/p j) f :=
    positive_sum p hp _ (fun d => by split; exact h d; exact le_rfl)
  have h₁ : included p j (X/p j) f ≤ included p j X f :=
    order_sum p hp hl _ _ (fun d => by split; exact h d; exact le_rfl) (fun _ => le_rfl)
  have h₂ := order_sum p hp hl f f h (fun _ => le_rfl)
  have he := remove p j (hp j) X f hf
  have h₃ : included p j X f ≤ S p X f / (p j - 1) := by
    rw [le_div_iff₀ (sub_pos.mpr (hp j))]
    linarith only [he,h₂,h0]
  rw [eq,abs_of_nonneg (by linarith only [he,h₁])]
  linarith only [he,h₃,h0]

theorem one_shift (hp : ∀ i, 1 < p i) (j : ι) {X : ℝ} (hX : 0 ≤ X) :
    |S p X (bit p j) - Z p (X/p j)| ≤ Z p X / (p j - 1) := by
  simpa [Z] using weighted_shift p hp j hX (fun _ => 1) (fun _ => rfl) (fun _ => zero_le_one)

theorem double_shift (hp : ∀ i, 2 ≤ p i) {j k : ι} (hj : j ≠ k)
    {X : ℝ} (hX : 0 ≤ X) :
    |S p X (fun d => bit p j d * bit p k d) - Z p (X/p j/p k)| ≤
      2*Z p X / (p j-1) + Z p X / (p k-1) := by
  have h : ∀ i, 1 < p i := fun i => by linarith [hp i]
  have h0 : 0 ≤ Z p X := positive_sum p h _ (fun _ => zero_le_one)
  have mono (i : ι) : Z p (X/p i) ≤ Z p X :=
    order_sum p h (div_le_self hX (h i).le) _ _ (fun _ => zero_le_one) (fun _ => le_rfl)
  have ha := weighted_shift p h j hX (bit p k)
    (fun d => by simp [bit,flipAt,hj.symm])
    (fun d => by unfold bit; split; linarith [hp k]; exact le_rfl)
  have hb := one_shift p h k (div_nonneg hX (by linarith [hp j] : 0 ≤ p j))
  have hu : S p X (bit p k) ≤ 2*Z p X := by
    have ht := (le_abs_self _).trans (one_shift p h k hX)
    have hd := div_le_self h0 (show 1 ≤ p k - 1 by linarith [hp k])
    linarith only [mono k, ht,hd]
  exact (abs_sub_le _ (S p (X/p j) (bit p k)) _).trans
    (add_le_add (ha.trans (div_le_div_of_nonneg_right hu (by linarith [hp j])))
      (hb.trans (div_le_div_of_nonneg_right (mono j) (by linarith [hp k]))))

/-- Finite errors for the two profiles in §14. The e terms measure
only the harmonic sum errors at the three reduced cutoffs. -/
theorem prime_profile (hp : ∀ i, 1 < p i) (j : ι) {X e t : ℝ} (hX : 0 ≤ X)
    (hm : |Z p (X/p j) - Z p X * max (1-t) 0| ≤ e) :
    |detector p X (single j) - Z p X * b₁ t| ≤
      Z p X / (p j - 1) + e := by
  rw [at_one p hp]
  have h := abs_le.mp (one_shift p hp j hX)
  have hb : b₁ t = 1-max (1-t) 0 := by unfold b₁; cases le_total t 1 <;> simp [min_def,max_def] <;> split_ifs <;> linarith
  rw [hb,abs_le]
  constructor <;> linarith only [h.1,h.2,(abs_le.mp hm).1,(abs_le.mp hm).2]

theorem semiprime_profile (hp : ∀ i, 2 ≤ p i) {j k : ι} (hj : j ≠ k)
    {X e t u : ℝ} (hX : 0 ≤ X)
    (hm : |Z p (X/p j) - Z p X * max (1-t) 0| ≤ e)
    (hn : |Z p (X/p k) - Z p X * max (1-u) 0| ≤ e)
    (hk : |Z p (X/p j/p k) - Z p X * max (1-t-u) 0| ≤ e) :
    |detector p X (two j k) - Z p X * b₂ t u| ≤
      3*e + 3*Z p X/(p j-1) + 2*Z p X/(p k-1) := by
  have h : ∀ i, 1 < p i := fun i => by linarith [hp i]
  rw [at_two p h X hj,b₂,abs_le]
  have hx := abs_le.mp (one_shift p h j hX)
  have hy := abs_le.mp (one_shift p h k hX)
  have hz := abs_le.mp (double_shift p hp hj hX)
  have eq (a b : ℝ) : a * Z p X / b = a * (Z p X / b) := mul_div_assoc _ _ _
  rw [eq] at hz
  rw [eq 3,eq 2]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2,
    (abs_le.mp hm).1,(abs_le.mp hm).2,(abs_le.mp hn).1,(abs_le.mp hn).2,
    (abs_le.mp hk).1,(abs_le.mp hk).2]

end QuadraticTwists.Detection
