import QuadraticTwists.Mono
import Mathlib.NumberTheory.ArithmeticFunction

/-! # The squarefree Hecke diagonal of §10 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Squarefree TraceError HarmonicBox Finset Real
open scoped Classical

namespace SharpDiagonal
variable {p r m n : ℕ}

theorem tau_prime_power_mul (hp : Nat.Prime p) (hc : p.Coprime r) (k : ℕ) :
    tau (p^k*r) = ((k:ℝ)+1)*tau r := by
  simp only [tau,← Nat.map_div_right_divisors,Finset.card_map,
    (hc.pow_left k).card_divisors_mul,← ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.sigma_zero_apply_prime_pow hp,Nat.cast_mul,Nat.cast_add,Nat.cast_one]

theorem divisors_split_prime (hp : Nat.Prime p) (hc : p.Coprime r) (F : ℕ → ℝ) :
    (∑ b ∈ (p*r).divisors, F b) = (∑ b ∈ r.divisors, F b) + ∑ b ∈ r.divisors, F (p*b) := by
  have h : (p*r).divisors = r.divisors ∪ r.divisors.image (p*·) := by
    ext b
    simp only [Nat.mem_divisors,mem_union,mem_image]
    constructor
    · rintro ⟨hd,hr⟩
      have hr' := right_ne_zero_of_mul hr
      by_cases hd' : p ∣ b
      · obtain ⟨c,rfl⟩ := hd'
        exact Or.inr ⟨c,⟨Nat.dvd_of_mul_dvd_mul_left hp.pos hd,hr'⟩,rfl⟩
      exact Or.inl ⟨(hp.coprime_iff_not_dvd.mpr hd').symm.dvd_of_dvd_mul_left hd,hr'⟩
    · rintro (⟨hd,hr⟩ | ⟨c,⟨hd,hr⟩,rfl⟩)
      · exact ⟨dvd_mul_of_dvd_right hd _,mul_ne_zero hp.ne_zero hr⟩
      · exact ⟨Nat.mul_dvd_mul_left _ hd,mul_ne_zero hp.ne_zero hr⟩
  have hd : Disjoint r.divisors (r.divisors.image (p*·)) := by
    refine disjoint_left.mpr ?_
    intro b hb hpb
    obtain ⟨c,_,rfl⟩ := mem_image.mp hpb
    exact hp.coprime_iff_not_dvd.mp hc (dvd_trans (dvd_mul_right _ _) (Nat.mem_divisors.mp hb).1)
  rw [h,sum_union hd,sum_image]
  exact fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h


def piece (D : Twist) (C : ℝ) (r : ℕ) :=
  alpha D r * tau r * (C - log r / 2)

def diagSum (D : Twist) (C : ℝ) (m n : ℕ) :=
  alpha D m * alpha D n * ∑ b ∈ (m.gcd n).divisors, piece D C (m/b*(n/b))

theorem diag_comm (D : Twist) (C : ℝ) (m n : ℕ) :
    diagSum D C m n = diagSum D C n m := by
  rw [diagSum,diagSum,Nat.gcd_comm,mul_comm (alpha D m)]
  congr 1
  exact sum_congr rfl fun b _ => by rw [Nat.mul_comm]

theorem piece_pow (D : Twist) (C : ℝ) (k : ℕ) (hp : Nat.Prime p)
    (hr : 0 < r) (hc : p.Coprime r) :
    piece D C (p^k*r) =
      alpha D p ^ k * ((k:ℝ)+1) * piece D (C-k*log p/2) r := by
  have ha : alpha D (p^k) = alpha D p ^ k := by
    induction k with
    | zero => rw [pow_zero,pow_zero,alpha_one]
    | succ k ih => rw [pow_succ,SecondStart.alpha_mul,ih,pow_succ]
  have := hp.pos
  rw [piece,piece,SecondStart.alpha_mul,ha,tau_prime_power_mul hp hc k,
    Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow]
  ring

theorem reduced (hm : 0 < m) (hn : 0 < n) (h₁ : p.Coprime m) (h₂ : p.Coprime n)
    {b : ℕ} (hb : b ∈ (m.gcd n).divisors) :
    b ∣ m ∧ b ∣ n ∧ 0 < m/b*(n/b) ∧ p.Coprime (m/b*(n/b)) := by
  have h := Nat.pos_of_mem_divisors hb
  obtain ⟨hx,hy⟩ := Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hb).1
  exact ⟨hx,hy,Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hm hx) h)
    (Nat.div_pos (Nat.le_of_dvd hn hy) h),
    (h₁.of_dvd_right (Nat.div_dvd_of_dvd hx)).mul_right
      (h₂.of_dvd_right (Nat.div_dvd_of_dvd hy))⟩

theorem step_one (D : Twist) (C : ℝ) (hp : Nat.Prime p) (ha : alpha D p ^ 2 = 1/(p:ℝ))
    (hm : 0 < m) (hn : 0 < n) (h₁ : p.Coprime m) (h₂ : p.Coprime n) :
    diagSum D C m (p*n) = 2/(p:ℝ) * diagSum D (C-log p/2) m n := by
  rw [diagSum,diagSum,h₁.gcd_mul_left_cancel_right n,SecondStart.alpha_mul D p n,
    Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨_,hy,hr,hc⟩ := reduced hm hn h₁ h₂ hb
  rw [Nat.mul_div_assoc p hy, mul_left_comm (m/b)]
  have he := piece_pow D C 1 hp hr hc
  norm_num at he
  rw [he]
  linear_combination 2 * alpha D m * alpha D n * piece D (C-log p/2) (m/b*(n/b)) * ha

theorem step_both (D : Twist) (C : ℝ) (hp : Nat.Prime p) (ha : alpha D p ^ 2 = 1/(p:ℝ))
    (hm : 0 < m) (hn : 0 < n) (h₁ : p.Coprime m) (h₂ : p.Coprime n) :
    diagSum D C (p*m) (p*n) =
      3/(p:ℝ)^2 * diagSum D (C-log p) m n + 1/(p:ℝ) * diagSum D C m n := by
  have hg := h₁.of_dvd_right (Nat.gcd_dvd_left m n)
  rw [diagSum,diagSum,diagSum,Nat.gcd_mul_left,divisors_split_prime hp hg,
    SecondStart.alpha_mul D p m,SecondStart.alpha_mul D p n,mul_add]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨hx,hy,hr,hc⟩ := reduced hm hn h₁ h₂ hb
  rw [Nat.mul_div_mul_left _ _ hp.pos,Nat.mul_div_mul_left _ _ hp.pos,
    Nat.mul_div_assoc p hx,Nat.mul_div_assoc p hy,
    show p*(m/b)*(p*(n/b)) = p^2*(m/b*(n/b)) by ring]
  have he := piece_pow D C 2 hp hr hc
  norm_num at he
  rw [he, show alpha D p * alpha D m * (alpha D p * alpha D n) =
    alpha D p ^ 2 * alpha D m * alpha D n by ring,ha]
  ring

variable (B : Box) (m n : Divisor B.Place)

def base (s : Finset B.Place) :=
  ∏ j ∈ s, A (B.p j) (m j) (n j)

def marked (j : B.Place) (s : Finset B.Place) :=
  ∏ i ∈ s, (if i = j then D (B.p i) else A (B.p i)) (m i) (n i)

def productKernel (C : ℝ) (s : Finset B.Place) :=
  C * base B m n s - ∑ j ∈ s, log (B.p j) * marked B m n j s

theorem product_insert (C : ℝ) {j : B.Place} {s : Finset B.Place} (hj : j ∉ s) :
    productKernel B m n C (insert j s) =
      A (B.p j) (m j) (n j) * productKernel B m n C s -
      log (B.p j) * D (B.p j) (m j) (n j) * base B m n s := by
  have hm : marked B m n j (insert j s) =
      D (B.p j) (m j) (n j) * base B m n s := by
    rw [marked,prod_insert hj,if_pos rfl,base]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    rw [if_neg (show i ≠ j from fun he => hj (he ▸ hi))]
  have he : (∑ i ∈ s, log (B.p i) * marked B m n i (insert j s)) =
      A (B.p j) (m j) (n j) * ∑ i ∈ s, log (B.p i) * marked B m n i s := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [marked,prod_insert hj,if_neg (show j ≠ i from fun e => hj (e.symm ▸ hi)),marked]
    ring
  rw [productKernel,productKernel,sum_insert hj,hm,he,base,prod_insert hj]
  unfold base
  ring

def partialNum (s : Finset B.Place) := ∏ j ∈ s, if m j then j.val else 1

theorem partial_pos (s : Finset B.Place) : 0 < partialNum B m s := by
  refine prod_pos fun j _ => ?_
  split
  · exact (in_support B _ j.property).pos
  · exact Nat.one_pos

theorem partial_coprime {j : B.Place} {s : Finset B.Place} (hj : j ∉ s) :
    j.val.Coprime (partialNum B m s) := by
  apply Nat.Coprime.prod_right
  intro i hi
  split
  · apply (Nat.coprime_primes (in_support B _ j.property) (in_support B _ i.property)).mpr
    exact fun h => hj ((Subtype.ext h : j = i).symm ▸ hi)
  · exact Nat.coprime_one_right _

theorem alpha_support (j : B.Place) : alpha B.J.D j.val ^ 2 = 1/(j.val:ℝ) := by
  apply (SecondStart.square_character _ _).trans
  apply if_pos
  rw [ZMod.isUnit_iff_coprime]
  have hp := in_support B _ j.property
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  apply (mem_sdiff.mp j.property).2
  rw [forbidden_eq]
  exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp,hd,B.J.D.positive.ne'⟩)


theorem expansion (C : ℝ) (s : Finset B.Place) :
    diagSum B.J.D C (partialNum B m s) (partialNum B n s) = productKernel B m n C s := by
  induction s using Finset.induction_on generalizing C with
  | empty => simp [partialNum,diagSum,piece,tau,productKernel,base,alpha_one]
  | @insert j s hj ih =>
    have hp := in_support B _ j.property
    have ha := alpha_support B j
    have hm := partial_pos B m s
    have hn := partial_pos B n s
    have h₁ := partial_coprime B m hj
    have h₂ := partial_coprime B n hj
    have hp' : (j.val:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [product_insert B m n C hj]
    have hnum (d : Divisor B.Place) : partialNum B d (insert j s) =
        (if d j then j.val else 1) * partialNum B d s :=
      prod_insert hj
    rw [hnum,hnum]
    cases h : m j <;> cases h' : n j <;> simp only [Bool.false_eq_true,if_false,if_true,
      one_mul,A,D,Box.p]
    · rw [ih]; ring
    · rw [step_one _ _ hp ha hm hn h₁ h₂,ih]
      unfold productKernel
      ring
    · rw [diag_comm,step_one _ _ hp ha hn hm h₂ h₁,diag_comm,ih]
      unfold productKernel
      ring
    · rw [step_both _ _ hp ha hm hn h₁ h₂,ih,ih]
      unfold productKernel
      field_simp
      ring


theorem num_univ : partialNum B m univ = ix B m := by
  rw [chosen_ix,chosen,prod_filter]
  rfl

/-- The offset is arbitrary so one may also shift the logarithm at fixed local primes. -/
theorem diag_eq_kernel (C : ℝ) :
    diagSum B.J.D C (ix B m) (ix B n) = Squarefree.kernel B.p C m n := by
  rw [← num_univ,← num_univ,expansion]
  rfl

end SharpDiagonal

open SharpDiagonal

/-- Diagonal for an arbitrary fixed Hecke index coprime to all selected primes. -/
theorem shifted_square_kernel (B : Box) (m n : Divisor B.Place)
    {s : ℕ} (hs : 0 < s) (hm : s.Coprime (ix B m)) (hn : s.Coprime (ix B n)) :
    alpha B.J.D (ix B m) * alpha B.J.D (ix B n) *
      (∑ b ∈ (Nat.gcd (ix B m) (ix B n)).divisors,
        squareMain B.J (s*(ix B m / b * (ix B n / b)))) =
    4 * cq B.J.D * alpha B.J.D s * tau s *
      Squarefree.kernel B.p (Cq B.J - log s/2) m n := by
  rw [← diag_eq_kernel,diagSum]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨_,_,hr,hc⟩ := reduced (ix_pos B m) (ix_pos B n) hm hn hb
  set r := ix B m / b * (ix B n / b)
  have ht : tau (s*r) = tau s * tau r := by
    simp only [tau,← Nat.map_div_right_divisors,Finset.card_map,
      hc.card_divisors_mul,Nat.cast_mul]
  have he : squareMain B.J (s*r) =
      4*cq B.J.D * alpha B.J.D (s*r) * tau (s*r) * (Cq B.J - log (↑(s*r:ℕ)) / 2) := by
    unfold squareMain alpha
    ring
  rw [he,ht,SecondStart.alpha_mul,Nat.cast_mul,
    log_mul (by positivity) (by positivity),piece]
  ring

/-- Exact square diagonal, including the logarithmic contribution, before
summing against either set of mollifier coefficients. -/
theorem square_kernel (B : Box) (m n : Divisor B.Place) :
    alpha B.J.D (ix B m) * alpha B.J.D (ix B n) *
      (∑ b ∈ (Nat.gcd (ix B m) (ix B n)).divisors,
        squareMain B.J (ix B m / b * (ix B n / b))) =
    4 * cq B.J.D * Squarefree.kernel B.p (Cq B.J) m n := by
  simpa [alpha_one,tau] using shifted_square_kernel B m n
    (s := 1) Nat.one_pos (Nat.coprime_one_left _) (Nat.coprime_one_left _)

end QuadraticTwists.Arithmetic.Sieve
