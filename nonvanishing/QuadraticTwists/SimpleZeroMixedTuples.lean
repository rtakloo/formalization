import QuadraticTwists.SimpleZeroLeibniz
import QuadraticTwists.SimpleZeroGenerating

/-! §21.1, (21.5). The exact mixed Taylor coefficient as a double tuple
sum over the prime places.

The two shifts of the mixed generating function enter each local block
only through `b_p = e^{-s l_p}` and `d_p = e^{-t l_p}`, so every partial
derivative of a block is again an explicit combination of exponentials.
Recording those derivatives as a family indexed by the two orders turns
the Leibniz rule of `SimpleZeroLeibniz` into an exact expansion of the
mixed coefficient over a pair of tuples of places: one tuple for the
derivatives in each shift. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve TraceError Filter Topology Finset Real Squarefree Typical HarmonicBox
open QuadraticTwists.Leibniz
open scoped Classical

/-- The constant local block: no derivative survives. -/
def dOne (a b : ℕ) : ℝ := if a = 0 ∧ b = 0 then 1 else 0

/-- Partial derivatives of `e^{-m s l}`: differentiating in the second
shift kills it. -/
def dS (l m : ℝ) (a b : ℕ) (s _t : ℝ) : ℝ :=
  if b = 0 then (-(m*l))^a * exp (-(m*s*l)) else 0

/-- Partial derivatives of `e^{-m t l}`. -/
def dT (l m : ℝ) (a b : ℕ) (_s t : ℝ) : ℝ :=
  if a = 0 then (-(m*l))^b * exp (-(m*t*l)) else 0

/-- Partial derivatives of `e^{-s l}e^{-t l}`: the only term of the local
blocks that survives a derivative in each shift. -/
def dST (l : ℝ) (a b : ℕ) (s t : ℝ) : ℝ :=
  (-l)^a * (-l)^b * (exp (-(s*l)) * exp (-(t*l)))

/-- The `(a,b)`-th partial derivative of the local block of the mixed
generating function at a place with `l = log p/T`. -/
def blockD (l p : ℝ) (a b : ℕ) (u v : Bool) (s t : ℝ) : ℝ :=
  match u, v with
  | false, false => dOne a b
  | false, true => (2*dOne a b - dS l 1 a b s t - dT l 1 a b s t)/(p-1)
  | true, false => (2*dOne a b - dS l 1 a b s t - dT l 1 a b s t)/(p-1)
  | true, true => (p*dOne a b + dS l 2 a b s t + dST l a b s t + dT l 2 a b s t
      - 4*(dS l 1 a b s t + dT l 1 a b s t) + 4*dOne a b)/(p-1)^2

theorem dOne_succ_left (a b : ℕ) : dOne (a+1) b = 0 := by simp [dOne]

theorem dOne_succ_right (a b : ℕ) : dOne a (b+1) = 0 := by simp [dOne]

theorem dS_derivS (l m : ℝ) (a b : ℕ) (t x : ℝ) :
    HasDerivAt (fun z => dS l m a b z t) (dS l m (a+1) b x t) x := by
  unfold dS
  by_cases hb : b = 0
  · simp only [if_pos hb]
    have h : HasDerivAt (fun z : ℝ => exp (-(m*z*l))) (-(m*l) * exp (-(m*x*l))) x := by
      have h1 : HasDerivAt (fun z : ℝ => -(m*z*l)) (-(m*l)) x := by
        simpa using (((hasDerivAt_id' x).const_mul m).mul_const l).neg
      convert h1.exp using 1
      ring
    convert h.const_mul ((-(m*l))^a) using 1
    ring
  · simp only [if_neg hb]
    exact hasDerivAt_const x 0

theorem dS_derivT (l m : ℝ) (a b : ℕ) (s t : ℝ) :
    HasDerivAt (fun z => dS l m a b s z) (dS l m a (b+1) s t) t := by
  unfold dS
  simp only [Nat.succ_ne_zero, if_neg]
  exact hasDerivAt_const t _

theorem dT_derivS (l m : ℝ) (a b : ℕ) (t x : ℝ) :
    HasDerivAt (fun z => dT l m a b z t) (dT l m (a+1) b x t) x := by
  unfold dT
  simp only [Nat.succ_ne_zero, if_neg]
  exact hasDerivAt_const x _

theorem dT_derivT (l m : ℝ) (a b : ℕ) (s t : ℝ) :
    HasDerivAt (fun z => dT l m a b s z) (dT l m a (b+1) s t) t := by
  unfold dT
  by_cases ha : a = 0
  · simp only [if_pos ha]
    have h : HasDerivAt (fun z : ℝ => exp (-(m*z*l))) (-(m*l) * exp (-(m*t*l))) t := by
      have h1 : HasDerivAt (fun z : ℝ => -(m*z*l)) (-(m*l)) t := by
        simpa using (((hasDerivAt_id' t).const_mul m).mul_const l).neg
      convert h1.exp using 1
      ring
    convert h.const_mul ((-(m*l))^b) using 1
    ring
  · simp only [if_neg ha]
    exact hasDerivAt_const t 0

theorem dST_derivS (l : ℝ) (a b : ℕ) (t x : ℝ) :
    HasDerivAt (fun z => dST l a b z t) (dST l (a+1) b x t) x := by
  unfold dST
  have h : HasDerivAt (fun z : ℝ => exp (-(z*l))) (-l * exp (-(x*l))) x := by
    have h1 : HasDerivAt (fun z : ℝ => -(z*l)) (-l) x := by
      simpa using ((hasDerivAt_id' x).mul_const l).neg
    convert h1.exp using 1
    ring
  convert ((h.mul_const (exp (-(t*l)))).const_mul ((-l)^a * (-l)^b)) using 1
  ring

theorem dST_derivT (l : ℝ) (a b : ℕ) (s t : ℝ) :
    HasDerivAt (fun z => dST l a b s z) (dST l a (b+1) s t) t := by
  unfold dST
  have h : HasDerivAt (fun z : ℝ => exp (-(z*l))) (-l * exp (-(t*l))) t := by
    have h1 : HasDerivAt (fun z : ℝ => -(z*l)) (-l) t := by
      simpa using ((hasDerivAt_id' t).mul_const l).neg
    convert h1.exp using 1
    ring
  convert ((h.const_mul (exp (-(s*l)))).const_mul ((-l)^a * (-l)^b)) using 1
  ring

theorem blockD_derivS (l p : ℝ) (a b : ℕ) (u v : Bool) (t x : ℝ) :
    HasDerivAt (fun z => blockD l p a b u v z t) (blockD l p (a+1) b u v x t) x := by
  have hs1 := dS_derivS l 1 a b t x
  have hs2 := dS_derivS l 2 a b t x
  have ht1 := dT_derivS l 1 a b t x
  have ht2 := dT_derivS l 2 a b t x
  have hst := dST_derivS l a b t x
  cases u <;> cases v <;> simp only [blockD]
  · rw [dOne_succ_left]
    exact hasDerivAt_const x (dOne a b)
  · convert ((((hasDerivAt_const x (2*dOne a b)).sub hs1).sub ht1).div_const (p-1)) using 1
    all_goals (first | rfl | (rw [dOne_succ_left]; ring) | ring)
  · convert ((((hasDerivAt_const x (2*dOne a b)).sub hs1).sub ht1).div_const (p-1)) using 1
    all_goals (first | rfl | (rw [dOne_succ_left]; ring) | ring)
  · convert (((((((hasDerivAt_const x (p*dOne a b)).add hs2).add hst).add ht2).sub
      ((hs1.add ht1).const_mul 4)).add
      (hasDerivAt_const x (4*dOne a b))).div_const ((p-1)^2)) using 1
    all_goals (first | rfl | (rw [dOne_succ_left]; ring) | ring)

theorem blockD_derivT (l p : ℝ) (a b : ℕ) (u v : Bool) (s t : ℝ) :
    HasDerivAt (fun z => blockD l p a b u v s z) (blockD l p a (b+1) u v s t) t := by
  have hs1 := dS_derivT l 1 a b s t
  have hs2 := dS_derivT l 2 a b s t
  have ht1 := dT_derivT l 1 a b s t
  have ht2 := dT_derivT l 2 a b s t
  have hst := dST_derivT l a b s t
  cases u <;> cases v <;> simp only [blockD]
  · rw [dOne_succ_right]
    exact hasDerivAt_const t (dOne a b)
  · convert ((((hasDerivAt_const t (2*dOne a b)).sub hs1).sub ht1).div_const (p-1)) using 1
    all_goals (first | rfl | (rw [dOne_succ_right]; ring) | ring)
  · convert ((((hasDerivAt_const t (2*dOne a b)).sub hs1).sub ht1).div_const (p-1)) using 1
    all_goals (first | rfl | (rw [dOne_succ_right]; ring) | ring)
  · convert (((((((hasDerivAt_const t (p*dOne a b)).add hs2).add hst).add ht2).sub
      ((hs1.add ht1).const_mul 4)).add
      (hasDerivAt_const t (4*dOne a b))).div_const ((p-1)^2)) using 1
    all_goals (first | rfl | (rw [dOne_succ_right]; ring) | ring)

/-- At order zero the derivative family is the local block itself. -/
theorem blockD_zero (l p : ℝ) (u v : Bool) (s t : ℝ) :
    blockD l p 0 0 u v s t = after p (exp (-(s*l))) (exp (-(t*l))) u v := by
  have hs : exp (-(2*s*l)) = exp (-(s*l))^2 := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have ht : exp (-(2*t*l)) = exp (-(t*l))^2 := by
    rw [← Real.exp_nat_mul]
    ring_nf
  cases u <;> cases v <;>
    simp only [blockD, after, dOne, dS, dT, dST, pow_zero, one_mul, if_pos, and_self] <;>
    norm_num [hs, ht] <;> ring

theorem z_eq_exp (I : Instance) (s : ℝ) (r : ℕ) : z I s r = exp (-(s * coordLog I r)) := by
  rw [z]
  congr 1
  ring

/-- The mixed generating function as a sum over pairs of squarefree
indices of a product of local blocks, one for each prime place. -/
theorem mixed_generating_blocks (B : Box) (w v : ℝ → ℝ) (s t : ℝ) :
    mixedGenerating B w v s t =
      ∑ k : Divisor B.Place × Divisor B.Place,
        (profileOf B w k.1 * profileOf B v k.2 / (factor B.J B.P * T B.J)) *
          ∏ j, blockD (coordLog B.J j.val) (B.p j) 0 0 (k.1 j) (k.2 j) s t := by
  rw [mixedGenerating, pair_tensor, Fintype.sum_prod_type, form, Finset.sum_div]
  refine sum_congr rfl fun m _ => ?_
  rw [Finset.sum_div]
  refine sum_congr rfl fun n _ => ?_
  have hprod : (∏ i, after (B.p i) (z B.J s i.val) (z B.J t i.val) (m i) (n i))
      = ∏ j, blockD (coordLog B.J j.val) (B.p j) 0 0 (m j) (n j) s t :=
    prod_congr rfl fun j _ => by rw [blockD_zero, z_eq_exp, z_eq_exp]
  rw [Squarefree.tensor, hprod]
  ring

/-- The exact mixed Taylor coefficient of (21.5): a sum over pairs of
squarefree indices and pairs of tuples of places, the tuples recording
which place each derivative in each shift hits. -/
theorem pair_power_tuples (B : Box) (w v : ℝ → ℝ) (M N : ℕ) :
    pairFunctional B w v (DiffTrace.power M N) =
      (-1:ℝ)^(M+N) * ∑ k : Divisor B.Place × Divisor B.Place,
        (profileOf B w k.1 * profileOf B v k.2 / (factor B.J B.P * T B.J)) *
          ∑ c : Fin M → B.Place, ∑ e : Fin N → B.Place,
            ∏ j, blockD (coordLog B.J j.val) (B.p j)
              (multi c j) (multi e j) (k.1 j) (k.2 j) 0 0 := by
  have hsq : ((-1:ℝ)^(M+N)) * ((-1:ℝ)^(M+N)) = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨M+N, rfl⟩
  have hgen : mixedGenerating B w v = fun s t =>
      ∑ k : Divisor B.Place × Divisor B.Place,
        (profileOf B w k.1 * profileOf B v k.2 / (factor B.J B.P * T B.J)) *
          ∏ j, blockD (coordLog B.J j.val) (B.p j) 0 0 (k.1 j) (k.2 j) s t :=
    funext fun s => funext fun t => mixed_generating_blocks B w v s t
  have h := mixed_coeff B w v M N
  rw [hgen] at h
  simp only at h
  rw [iteratedDeriv_sum_prod₂ (ι := B.Place) (κ := Divisor B.Place × Divisor B.Place)
      (fun k => profileOf B w k.1 * profileOf B v k.2 / (factor B.J B.P * T B.J))
      (fun k a b j s t => blockD (coordLog B.J j.val) (B.p j) a b (k.1 j) (k.2 j) s t)
      (fun k a b j y x => blockD_derivS (coordLog B.J j.val) (B.p j) a b (k.1 j) (k.2 j) y x)
      (fun k a b j x y => blockD_derivT (coordLog B.J j.val) (B.p j) a b (k.1 j) (k.2 j) x y)
      M N 0 0] at h
  rw [h, ← mul_assoc, hsq, one_mul]

/-- The local block of (21.5) at zero shifts, in the two derivative
orders `a` (first shift) and `b` (second shift). -/
def blockVal (l p : ℝ) (a b : ℕ) (u v : Bool) : ℝ := blockD l p a b u v 0 0

/-- An index containing the place in neither factor contributes only
when no derivative hits it. -/
theorem blockVal_none (l p : ℝ) {a b : ℕ} (h : ¬(a = 0 ∧ b = 0)) :
    blockVal l p a b false false = 0 := by
  simp [blockVal, blockD, dOne, h]

theorem blockVal_none_zero (l p : ℝ) : blockVal l p 0 0 false false = 1 := by
  simp [blockVal, blockD, dOne]

/-- With no derivative the off-diagonal blocks vanish: this is the
difference with (21.4), where the entry at exponent one has the constant
term `1/(p-1)`. -/
theorem blockVal_left_zero (l p : ℝ) : blockVal l p 0 0 true false = 0 := by
  simp [blockVal, blockD, dOne, dS, dT]
  norm_num

theorem blockVal_right_zero (l p : ℝ) : blockVal l p 0 0 false true = 0 := by
  simp [blockVal, blockD, dOne, dS, dT]
  norm_num

/-- With no derivative the diagonal block is the squarefree mass
`1/(p-1)`: these are the places of the common squarefree index. -/
theorem blockVal_both_zero {p : ℝ} (hp : p ≠ 1) (l : ℝ) :
    blockVal l p 0 0 true true = 1/(p-1) := by
  have hp' : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  simp only [blockVal, blockD, dOne, dS, dT, dST, pow_zero, one_mul, and_self, if_pos,
    neg_zero, zero_mul, Real.exp_zero, mul_one, if_true]
  field_simp
  ring

/-- An off-diagonal block with derivatives in one shift only. -/
theorem blockVal_left_pure (l p : ℝ) {a b : ℕ} (h : ¬(a = 0 ∧ b = 0)) (hab : a = 0 ∨ b = 0) :
    blockVal l p a b true false = -((-l)^(a+b)/(p-1)) := by
  rcases hab with ha | hb
  · have hb : b ≠ 0 := by rintro rfl; exact h ⟨ha, rfl⟩
    subst ha
    simp [blockVal, blockD, dOne, dS, dT, hb, h]
    ring
  · have ha : a ≠ 0 := by rintro rfl; exact h ⟨rfl, hb⟩
    subst hb
    simp [blockVal, blockD, dOne, dS, dT, ha, h]
    ring

theorem blockVal_right_pure (l p : ℝ) {a b : ℕ} (h : ¬(a = 0 ∧ b = 0)) (hab : a = 0 ∨ b = 0) :
    blockVal l p a b false true = -((-l)^(a+b)/(p-1)) := by
  rcases hab with ha | hb
  · have hb : b ≠ 0 := by rintro rfl; exact h ⟨ha, rfl⟩
    subst ha
    simp [blockVal, blockD, dOne, dS, dT, hb, h]
    ring
  · have ha : a ≠ 0 := by rintro rfl; exact h ⟨rfl, hb⟩
    subst hb
    simp [blockVal, blockD, dOne, dS, dT, ha, h]
    ring

/-- An off-diagonal block hit in both shifts vanishes exactly. -/
theorem blockVal_left_mixed (l p : ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    blockVal l p a b true false = 0 := by
  simp [blockVal, blockD, dOne, dS, dT, ha, hb]

theorem blockVal_right_mixed (l p : ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    blockVal l p a b false true = 0 := by
  simp [blockVal, blockD, dOne, dS, dT, ha, hb]

/-- A diagonal block hit in both shifts: the size is `l^{a+b}/(p-1)^2`,
one power of `p` smaller than the off-diagonal blocks. -/
theorem blockVal_both_mixed (l p : ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    blockVal l p a b true true = (-l)^(a+b)/(p-1)^2 := by
  simp only [blockVal, blockD, dOne, dS, dT, dST, ha, hb, if_neg, neg_zero, zero_mul,
    Real.exp_zero, mul_one, and_false, false_and, if_false, ite_false]
  rw [pow_add]
  ring

/-- A diagonal block hit in one shift only. -/
theorem blockVal_both_left (l p : ℝ) {a : ℕ} (ha : a ≠ 0) :
    blockVal l p a 0 true true = ((-(2*l))^a - 3*(-l)^a)/(p-1)^2 := by
  simp only [blockVal, blockD, dOne, dS, dT, dST, ha, if_neg, neg_zero, zero_mul, mul_zero,
    Real.exp_zero, mul_one, pow_zero, and_false, false_and, if_false, ite_false, if_true,
    eq_self_iff_true, true_and]
  ring

theorem blockVal_both_right (l p : ℝ) {b : ℕ} (hb : b ≠ 0) :
    blockVal l p 0 b true true = ((-(2*l))^b - 3*(-l)^b)/(p-1)^2 := by
  simp only [blockVal, blockD, dOne, dS, dT, dST, hb, if_neg, neg_zero, zero_mul, mul_zero,
    Real.exp_zero, mul_one, pow_zero, one_mul, and_true, true_and, if_false, ite_false,
    if_true, eq_self_iff_true]
  ring

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
