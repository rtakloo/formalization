import QuadraticTwists.MixedCharacter
import QuadraticTwists.MixedEntry

/-! # Exact deletion of one prime in a mixed rectangular sum -/
noncomputable section
namespace QuadraticTwists.MixedSeries
open Finset Arithmetic Arithmetic.MixedCharacter

variable (R : Pair)

theorem psi_product (a b : ℕ) :
    MixedDiagonal.ψ R (a*b) = MixedDiagonal.ψ R a * MixedDiagonal.ψ R b := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,← real_cast,← real_cast,← real_cast,Nat.cast_mul,map_mul]

open ArithmeticFunction
open scoped ArithmeticFunction

theorem coeff_signed_conv (n : ℕ) :
    coeff (signed R) n = (signed R * ζ) n := by
  rw [coe_mul_zeta_apply,Nat.divisors,Nat.Ico_succ_right]
  rw [coeff,cut,Nat.floor_natCast,← sum_filter]

theorem coeff_signed_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    coeff (signed R) (p^(k+1)) = 1 - MixedDiagonal.ψ R p := by
  rw [coeff_signed_conv,coe_mul_zeta_apply,Nat.sum_divisors_prime_pow hp,sum_range_succ',
    Nat.pow_zero,(signed_mult R).map_one]
  have he (i : ℕ) : signed R (p^(i+1)) = if i = 0 then signed R p else 0 := by
    rw [signed_value,moebius_apply_prime_pow hp (Nat.succ_ne_zero _)]
    by_cases hi : i = 0
    · simp [hi,signed_value,moebius_apply_prime hp]
    simp [hi]
  simp_rw [he]
  rw [sum_ite_eq',if_pos (mem_range.mpr (Nat.succ_pos _)),signed_value,moebius_apply_prime hp]
  push_cast
  ring

theorem coeff_signed_coprime {a b : ℕ} (hc : a.Coprime b) :
    coeff (signed R) (a*b) = coeff (signed R) a * coeff (signed R) b := by
  simp only [coeff_signed_conv]
  exact ((signed_mult R).mul isMultiplicative_zeta.natCast).map_mul_of_coprime hc

theorem coeff_signed_step {p i : ℕ} (hp : p.Prime) (hi : 0 < i) :
    coeff (signed R) (p*i) = coeff (signed R) i -
      MixedDiagonal.ψ R p * (if p ∣ i then 0 else coeff (signed R) i) := by
  by_cases hd : p ∣ i
  · rw [if_pos hd,mul_zero,sub_zero]
    obtain ⟨k,r,hpr,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hi.ne' p hp.ne_one
    cases k with
    | zero => simp [hpr] at hd
    | succ k =>
      have hc := hp.coprime_iff_not_dvd.mpr hpr
      rw [← mul_assoc,← pow_succ',coeff_signed_coprime R (hc.pow_left _),
        coeff_signed_coprime R (hc.pow_left _),coeff_signed_pow R hp,coeff_signed_pow R hp]
  rw [if_neg hd,coeff_signed_coprime R (hp.coprime_iff_not_dvd.mpr hd),
    show coeff (signed R) p = 1 - MixedDiagonal.ψ R p from by simpa using coeff_signed_pow R hp 0]
  ring

/-- Dilation of a real cutoff by a positive integer, with both endpoints included. -/
theorem cut_multiples {p : ℕ} (hp : 0 < p) (x : ℝ) (f : ℕ → ℝ) :
    ∑ i ∈ (cut x).filter (p ∣ ·), f i = ∑ i ∈ cut (x/p), f (p*i) := by
  have ht : 0 < (p:ℝ) := by exact_mod_cast hp
  symm
  apply sum_bij (fun i _ => p*i)
  · intro i hi
    refine mem_filter.mpr ⟨member (Nat.mul_pos hp (mem_Icc.mp hi).1) ?_,dvd_mul_right _ _⟩
    rw [Nat.cast_mul,mul_comm]
    exact (le_div_iff₀ ht).mp (bounds hi).2
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hp he
  · intro m hm
    obtain ⟨hm,i,rfl⟩ := mem_filter.mp hm
    refine ⟨i,member (Nat.pos_of_mul_pos_left (mem_Icc.mp hm).1) ?_,rfl⟩
    rw [le_div_iff₀ ht,mul_comm,← Nat.cast_mul]
    exact (bounds hm).2
  · intros; rfl

theorem cut_peel {p : ℕ} (hp : p.Prime) (x : ℝ) (f g : ℕ → ℝ)
    (hfg : ∀ i, ¬p ∣ i → f i = g i) :
    (∑ i ∈ cut x, f i) - (∑ i ∈ cut x, g i) =
      ∑ i ∈ cut (x/p), (f (p*i) - g (p*i)) := by
  rw [← sum_sub_distrib,← cut_multiples hp.pos x (fun i => f i - g i)]
  symm
  refine sum_subset (filter_subset _ _) fun i hi hn => sub_eq_zero.mpr (hfg _ ?_)
  exact fun hd => hn (mem_filter.mpr ⟨hi,hd⟩)

theorem free_add_prime (S : Finset ℕ) (p i : ℕ) :
    free (insert p S) i ↔ ¬p ∣ i ∧ free S i := by simp [free]

theorem free_mul_prime {S : Finset ℕ} (hS : ∀ q ∈ S, Nat.Prime q)
    {p : ℕ} (hp : Nat.Prime p) (ho : p ∉ S) (i : ℕ) :
    free S (p*i) ↔ free S i := by
  constructor
  · exact fun h q hq hd => h q hq (dvd_mul_of_dvd_right hd _)
  intro h q hq hd
  rcases (hS q hq).dvd_mul.mp hd with hqp | hqi
  · exact ho (((Nat.prime_dvd_prime_iff_eq (hS q hq) hp).mp hqp) ▸ hq)
  exact h q hq hqi

def sievedH (S : Finset ℕ) (i : ℕ) := if free S i then h (signed R) i else 0
def sievedL (S : Finset ℕ) := summatory (fun c => if free S c then MixedDiagonal.ψ R c else 0)

variable {S : Finset ℕ} (hS : ∀ q ∈ S, Nat.Prime q)
    {p : ℕ} (hp : Nat.Prime p) (ho : p ∉ S)

include hS hp ho in
theorem sievedH_step {i : ℕ} (hi : 0 < i) :
    sievedH R S (p*i) - sievedH R (insert p S) (p*i) =
      1/(p:ℝ) * sievedH R S i -
        (MixedDiagonal.ψ R p / p) * sievedH R (insert p S) i := by
  simp only [sievedH,free_add_prime,free_mul_prime hS hp ho,dvd_mul_right,
    not_true_eq_false,false_and,if_false,sub_zero]
  by_cases hf : free S i
  · simp only [hf, and_true, if_true,h,Nat.cast_mul,coeff_signed_step R hp hi]
    split_ifs <;> ring
  simp [hf]

include hS hp ho in
theorem sievedH_test (x : ℝ) (w : ℝ → ℝ) :
    (∑ i ∈ cut x, sievedH R S i * w (x/i)) -
      (∑ i ∈ cut x, sievedH R (insert p S) i * w (x/i)) =
    1/(p:ℝ) * (∑ i ∈ cut (x/p), sievedH R S i * w (x/p/i)) -
      (MixedDiagonal.ψ R p / p) *
        (∑ i ∈ cut (x/p), sievedH R (insert p S) i * w (x/p/i)) := by
  rw [cut_peel hp x _ _ (by intro i hd; simp [sievedH,free_add_prime,hd]),
    mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← sub_mul,sievedH_step R hS hp ho (mem_Icc.mp hi).1,Nat.cast_mul,← div_div]
  ring

include hS hp ho in
theorem sievedL_step (x : ℝ) :
    sievedL R S x - (MixedDiagonal.ψ R p / p) * sievedL R S (x/p) =
      sievedL R (insert p S) x := by
  rw [sub_eq_iff_eq_add,← sub_eq_iff_eq_add']
  unfold sievedL summatory
  rw [cut_peel hp x _ _ (by intro i hd; simp [free_add_prime,hd]),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [free_add_prime,free_mul_prime hS hp ho,dvd_mul_right,
    not_true_eq_false,false_and,if_false,sub_zero,zero_div,Nat.cast_mul,psi_product]
  split <;> ring

/-- Keep the three prime restrictions separate until all three differences
have been applied. -/
def sieveGrid (A B C : Finset ℕ) (x y : ℝ) :=
  ∑ i ∈ cut x, ∑ j ∈ cut y, sievedH R A i * sievedH R B j *
    sievedL R C (min (x/i) (y/j))

theorem sieveGrid_flip (A B C : Finset ℕ) (x y : ℝ) :
    sieveGrid R A B C x y = sieveGrid R B A C y x := by
  unfold sieveGrid
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [min_comm,mul_comm (sievedH R A i)]

include hS hp ho in
theorem sieveGrid_du (B C : Finset ℕ) :
    du p (1/p) (sieveGrid R S B C) =
      du p (MixedDiagonal.ψ R p / p) (sieveGrid R (insert p S) B C) := by
  funext x y
  have he := sievedH_test R hS hp ho x
    (fun u => ∑ j ∈ cut y, sievedH R B j * sievedL R C (min u (y/j)))
  simp only [mul_sum,← mul_assoc] at he
  simp only [du,sieveGrid,mul_sum,← mul_assoc]
  linarith only [he]

include hS hp ho in
theorem sieveGrid_dv (A C : Finset ℕ) :
    dv p (1/p) (sieveGrid R A S C) =
      dv p (MixedDiagonal.ψ R p / p) (sieveGrid R A (insert p S) C) := by
  funext x y
  simp only [dv,sieveGrid_flip R A S C,sieveGrid_flip R A (insert p S) C]
  exact congrFun (congrFun (sieveGrid_du R hS hp ho A C) y) x

theorem sievedL_small (S : Finset ℕ) {x : ℝ} (hx : x < 1) : sievedL R S x = 0 := by
  have he : cut x = ∅ := by
    refine Finset.eq_empty_of_forall_not_mem ?_
    intro i hi
    have h₁ : (1:ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
    exact (not_le.mpr hx) (h₁.trans (bounds hi).2)
  simp [sievedL,summatory,he]

/-- Terms beyond either shortened edge vanish because the common
summation variable starts at one. This permits subtraction on one grid. -/
theorem sieveGrid_extend (A B C : Finset ℕ) (u v x y : ℝ)
    (hx : cut u ⊆ cut x) (hy : cut v ⊆ cut y) :
    sieveGrid R A B C u v =
      ∑ i ∈ cut x, ∑ j ∈ cut y, sievedH R A i * sievedH R B j *
        sievedL R C (min (u/i) (v/j)) := by
  unfold sieveGrid
  trans ∑ i ∈ cut u, ∑ j ∈ cut y, sievedH R A i * sievedH R B j *
    sievedL R C (min (u/i) (v/j))
  · refine sum_congr rfl fun i _ => sum_subset hy ?_
    intro j hj hn
    have hjv : v < j := lt_of_not_ge fun he => hn (member (mem_Icc.mp hj).1 he)
    rw [sievedL_small R C (lt_of_le_of_lt (min_le_right _ _)
      ((div_lt_one (bounds hj).1).mpr hjv)),mul_zero]
  refine sum_subset hx ?_
  intro i hi hn
  refine sum_eq_zero fun j _ => ?_
  have hiu : u < i := lt_of_not_ge fun he => hn (member (mem_Icc.mp hi).1 he)
  rw [sievedL_small R C (lt_of_le_of_lt (min_le_left _ _)
    ((div_lt_one (bounds hi).1).mpr hiu)),mul_zero]

include hS hp ho in
theorem sieveGrid_dw (A B : Finset ℕ) :
    dw p (MixedDiagonal.ψ R p / p) (sieveGrid R A B S) =
      sieveGrid R A B (insert p S) := by
  funext x y
  have sub (z : ℝ) : cut (z/p) ⊆ cut z := by
    intro i hi
    have he := (le_div_iff₀ (by exact_mod_cast hp.pos : 0 < (p:ℝ))).mp (bounds hi).2
    exact member (mem_Icc.mp hi).1 ((le_mul_of_one_le_right (bounds hi).1.le
      (by exact_mod_cast hp.pos : (1:ℝ) ≤ p)).trans he)
  rw [dw,sieveGrid_extend R A B S _ _ x y (sub x) (sub y),sieveGrid,sieveGrid,
    mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [div_right_comm x (p:ℝ),div_right_comm y (p:ℝ),
    min_div_div_right (Nat.cast_nonneg p),← sievedL_step R hS hp ho]
  ring

/-- Exact local sieve identity. Real cutoffs can be arbitrary, and the
local character value can vanish. -/
theorem sieve_step (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    {p : ℕ} (hp : Nat.Prime p) (ho : p ∉ S) :
    num p (MixedDiagonal.ψ R p) (rect (signed R) (MixedDiagonal.ψ R) S) =
    den p (MixedDiagonal.ψ R p) (rect (signed R) (MixedDiagonal.ψ R) (insert p S)) := by
  change num p (MixedDiagonal.ψ R p) (sieveGrid R S S S) =
    den p (MixedDiagonal.ψ R p) (sieveGrid R (insert p S) (insert p S) (insert p S))
  have comm (a b : ℝ) (f : Plane) : du p a (dv p b f) = dv p b (du p a f) := by
    funext x y
    unfold du dv
    ring
  rw [num,sieveGrid_dw R hS hp ho,sieveGrid_dv R hS hp ho,comm,
    sieveGrid_du R hS hp ho,den,comm]


end QuadraticTwists.MixedSeries
