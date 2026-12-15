import QuadraticTwists.SimpleZeroDivisors

/-! §21.1. The generating function of the mixed coefficients and
its prime-by-prime factorization before the squarefree change of basis. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve TraceError Filter Topology Finset Real Squarefree Typical HarmonicBox SharpDiagonal
open scoped Classical

def z (I : Instance) (s : ℝ) (r : ℕ) := exp (-s * coordLog I r)
def zetaTest (s t : ℝ) : Kernel := fun x y => exp (-s*x) * exp (-t*y)
def convolution (I : Instance) (s t : ℝ) (r : ℕ) :=
  ∑ u ∈ r.divisorsAntidiagonal, z I s u.1 * z I t u.2

variable (I : Instance) (s t : ℝ) {m n p r : ℕ}

theorem z_one : z I s 1 = 1 := by simp [z,coordLog]

theorem z_mul (hm : 0 < m) (hn : 0 < n) : z I s (m*n) = z I s m * z I s n := by
  rw [z,z,z,coord_mul I hm hn,mul_add,exp_add,mul_comm]

theorem convolution_mul (h : m.Coprime n) :
    convolution I s t (m*n) = convolution I s t m * convolution I s t n := by
  unfold convolution
  rw [divisor_split h (fun i j => z I s i * z I t j),sum_mul_sum]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
  have hu' : 0 < u.1*u.2 := (Nat.mem_divisorsAntidiagonal.mp hu).1.symm ▸
    Nat.pos_of_ne_zero (Nat.mem_divisorsAntidiagonal.mp hu).2
  have hv' : 0 < v.1*v.2 := (Nat.mem_divisorsAntidiagonal.mp hv).1.symm ▸
    Nat.pos_of_ne_zero (Nat.mem_divisorsAntidiagonal.mp hv).2
  rw [z_mul _ _ (Nat.pos_of_mul_pos_right hu') (Nat.pos_of_mul_pos_right hv'),
    z_mul _ _ (Nat.pos_of_mul_pos_left hu') (Nat.pos_of_mul_pos_left hv')]
  ring

theorem convolution_prime (hp : p.Prime) :
    convolution I s t p = z I s p + z I t p := by
  rw [convolution,Nat.sum_divisorsAntidiagonal (fun i j => z I s i * z I t j),
    hp.divisors,sum_insert (by simp [hp.ne_one.symm])]
  simp [z_one,Nat.div_self hp.pos,add_comm]

theorem convolution_square (hp : p.Prime) :
    convolution I s t (p^2) = z I s p ^ 2 + z I s p * z I t p + z I t p ^ 2 := by
  rw [convolution,Nat.sum_divisorsAntidiagonal (fun i j => z I s i * z I t j),
    Nat.sum_divisors_prime_pow hp]
  simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one,Nat.div_one,z_one,
    Nat.div_self (Nat.mul_pos hp.pos hp.pos),sq,Nat.mul_div_cancel_left _ hp.pos,z_mul I s hp.pos hp.pos,
    z_mul I t hp.pos hp.pos]
  ring

def entry (I : Instance) (s t : ℝ) (m n : ℕ) :=
  alpha I.D m * alpha I.D n * ∑ b ∈ (m.gcd n).divisors,
    alpha I.D (m/b*(n/b)) * convolution I s t (m/b*(n/b))

theorem entry_symm (m n : ℕ) : entry I s t m n = entry I s t n m := by
  rw [entry,entry,Nat.gcd_comm,mul_comm (alpha I.D m)]
  congr 1
  exact sum_congr rfl fun b _ => by rw [Nat.mul_comm]

theorem entry_one (hp : p.Prime) (ha : alpha I.D p ^ 2 = 1/(p:ℝ))
    (hm : 0 < m) (hn : 0 < n) (h₁ : p.Coprime m) (h₂ : p.Coprime n) :
    entry I s t m (p*n) = (z I s p + z I t p)/(p:ℝ) * entry I s t m n := by
  rw [entry,entry,h₁.gcd_mul_left_cancel_right n,SecondStart.alpha_mul I.D p n,
    Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨_,hy,_,hc⟩ := reduced hm hn h₁ h₂ hb
  rw [Nat.mul_div_assoc p hy,mul_left_comm (m/b),SecondStart.alpha_mul I.D p,
    convolution_mul _ _ _ hc,convolution_prime _ _ _ hp]
  linear_combination (z I s p + z I t p) * alpha I.D m * alpha I.D n *
    alpha I.D (m/b*(n/b)) * convolution I s t (m/b*(n/b)) * ha

theorem entry_both (hp : p.Prime) (ha : alpha I.D p ^ 2 = 1/(p:ℝ))
    (hm : 0 < m) (hn : 0 < n) (h₁ : p.Coprime m) (h₂ : p.Coprime n) :
    entry I s t (p*m) (p*n) =
      (p + z I s p ^ 2 + z I s p * z I t p + z I t p ^ 2)/(p:ℝ)^2 * entry I s t m n := by
  have hg := h₁.of_dvd_right (Nat.gcd_dvd_left m n)
  rw [entry,entry,Nat.gcd_mul_left,divisors_split_prime hp hg,
    SecondStart.alpha_mul I.D p m,SecondStart.alpha_mul I.D p n,mul_add]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨hx,hy,_,hc⟩ := reduced hm hn h₁ h₂ hb
  rw [Nat.mul_div_mul_left _ _ hp.pos,Nat.mul_div_mul_left _ _ hp.pos,
    Nat.mul_div_assoc p hx,Nat.mul_div_assoc p hy,
    show p*(m/b)*(p*(n/b)) = p^2*(m/b*(n/b)) by ring,
    convolution_mul _ _ _ (hc.pow_left 2),convolution_square _ _ _ hp,
    SecondStart.alpha_mul I.D (p^2),show alpha I.D (p^2) = 1/(p:ℝ) by
      rw [sq,SecondStart.alpha_mul,← sq,ha],
    show alpha I.D p * alpha I.D m * (alpha I.D p * alpha I.D n) =
      alpha I.D p ^ 2 * alpha I.D m * alpha I.D n by ring,ha]
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp
  ring

def before (p b d : ℝ) : Block
  | false,false => 1
  | false,true => (b+d)/p
  | true,false => (b+d)/p
  | true,true => (p+b^2+b*d+d^2)/p^2

def after (p b d : ℝ) : Block
  | false,false => 1
  | false,true => (2-b-d)/(p-1)
  | true,false => (2-b-d)/(p-1)
  | true,true => (p+b^2+b*d+d^2-4*(b+d)+4)/(p-1)^2

theorem transform_matrix {p : ℝ} (hp : 1 < p) (b d : ℝ) :
    Squarefree.join (transpose (Squarefree.inv p))
      (Squarefree.join (before p b d) (Squarefree.inv p)) = after p b d := by
  have hp' : p ≠ 0 := by linarith
  have hh : p-1 ≠ 0 := by linarith
  funext r c
  cases r <;> cases c <;> simp [Squarefree.join,Fintype.sum_bool,transpose,Squarefree.inv,
    before,after] <;> field_simp <;> ring

variable (B : Box) (u v : Divisor B.Place)

def shiftedBlock (B : Box) (s t : ℝ) (j : B.Place) :=
  before (B.p j) (z B.J s j.val) (z B.J t j.val)

theorem entry_prod (S : Finset B.Place) :
    entry B.J s t (partialNum B u S) (partialNum B v S) =
      ∏ j ∈ S, shiftedBlock B s t j (u j) (v j) := by
  induction S using Finset.induction_on with
  | empty => simp [partialNum,entry,alpha_one,convolution,z_one]
  | @insert j S hj ih =>
    have hp := in_support B _ j.property
    have ha := alpha_support B j
    have hm := partial_pos B u S
    have hn := partial_pos B v S
    have h₁ := partial_coprime B u hj
    have h₂ := partial_coprime B v hj
    have hnum (d : Divisor B.Place) : partialNum B d (insert j S) =
        (if d j then j.val else 1) * partialNum B d S := prod_insert hj
    rw [prod_insert hj,hnum,hnum,← ih]
    cases h : u j <;> cases h' : v j <;> simp only [Bool.false_eq_true,if_false,if_true,
      one_mul,shiftedBlock,before,Box.p]
    · exact entry_one B.J s t hp ha hm hn h₁ h₂
    · rw [entry_symm,entry_one B.J s t hp ha hn hm h₂ h₁,entry_symm]
    · exact entry_both B.J s t hp ha hm hn h₁ h₂

theorem entry_tensor : entry B.J s t (ix B u) (ix B v) =
    tensor (shiftedBlock B s t) u v := by
  rw [← num_univ,← num_univ,entry_prod]
  rfl

theorem pair_tensor (w v : ℝ → ℝ) :
    pairFunctional B w v (zetaTest s t) =
      form (fun j => after (B.p j) (z B.J s j.val) (z B.J t j.val))
        (profileOf B w) (profileOf B v) / (factor B.J B.P * T B.J) := by
  have h : pairTerm B (profileOf B w) (profileOf B v) 1 (actAt B.J (zetaTest s t)) =
      form (shiftedBlock B s t) (Squarefree.coeff B.p (profileOf B w))
        (Squarefree.coeff B.p (profileOf B v)) := by
    unfold form pairTerm
    simp only [one_mul,← entry_tensor]
    rfl
  change pairTerm B _ _ _ _ / _ = _
  rw [h,Squarefree.coeff,Squarefree.congruence]
  simp_rw [shiftedBlock,transform_matrix (B.prime_gt _)]

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
