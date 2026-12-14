import QuadraticTwists.FirstMoment

/-! # From the two approximate functional equations to (5.2) and (5.3)
Use the common rectangular truncation m' < N, n < N before any divisor
substitution. The resulting cutoff is u*m < N, n < N.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.SecondStart
open Finset Filter Topology Real Sieve Functional TraceError FirstMoment

def Hecke : Prop :=
  ∀ (F : Population) (i : Fin F.d) (r t : ℕ), 0 < r → 0 < t →
    eigen F i r * eigen F i t =
    ∑ u ∈ r.divisors, if u ∣ t then eigen F i (r/u*(t/u)) else 0

theorem alpha_mul (D : Twist) (m n : ℕ) :
    alpha D (m*n) = alpha D m * alpha D n := by
  have hc : D.value (m*n) = D.value m * D.value n := by simp [Twist.value]
  unfold alpha
  rw [hc,chi_real D m,chi_real D n,← Complex.ofReal_mul,Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_re,
    Nat.cast_mul,Real.sqrt_mul (by positivity),div_mul_div_comm]

theorem multiples (N u : ℕ) (hu : 0 < u) (f : ℕ → ℝ) :
    (∑ t ∈ range N, if u ∣ t then f t else 0) =
      ∑ m ∈ (range N).filter (fun m => u*m < N), f (u*m) := by
  rw [← sum_filter]
  symm
  apply sum_bij' (fun m _ => u*m) (fun t _ => t/u)
  · intro m hm
    exact mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp hm).2,dvd_mul_right u m⟩
  · intro t ht
    obtain ⟨h,h'⟩ := mem_filter.mp ht
    have he := mem_range.mp h
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.div_le_self _ _).trans_lt he),
      by rwa [Nat.mul_div_cancel' h']⟩
  · exact fun _ _ => Nat.mul_div_cancel_left _ hu
  · exact fun _ h => Nat.mul_div_cancel' (mem_filter.mp h).2
  · exact fun _ _ => rfl

variable (J : Instance)
def partialValue (i : Fin J.F.d) (N : ℕ) :=
  ∑ m ∈ range N, coeffV J (V J) m * eigen J.F i m

theorem limit (H : External) (a : sign J.F J.D = 1) (i : Fin J.F.d) :
    Tendsto (partialValue J i) atTop (𝓝 (central J i)) := by
  obtain ⟨L⟩ := H.lau J a i
  exact (symmetric J i L (shift H.contour) (MellinBounds.integrable_kernel J)
    (real_coeff H J)).tendsto_sum_nat

def support (u N : ℕ) := (range N).filter (fun m => u*m < N)
def piece (u m : ℕ) := alpha J.D m * V J (u*m)

theorem insert (H : Hecke) (i : Fin J.F.d) (N r : ℕ) (hr : 0 < r) :
    eigen J.F i r * partialValue J i N =
      ∑ u ∈ r.divisors, 2*alpha J.D u *
        ∑ m ∈ support u N, piece J u m * eigen J.F i (r/u*m) := by
  let v := coeffV J (V J)
  let Z := fun u t => v t * eigen J.F i (r/u*(t/u))
  have e (t : ℕ) :
      eigen J.F i r * (v t * eigen J.F i t) =
        ∑ u ∈ r.divisors, if u ∣ t then Z u t else 0 := by
    by_cases ht : t = 0
    · simp [ht,Z,v,coeffV,alpha]
    rw [mul_left_comm,H _ i r t hr (Nat.pos_of_ne_zero ht),mul_sum]
    exact sum_congr rfl fun u _ => by simp [Z,mul_ite]
  change eigen J.F i r * (∑ t ∈ range N, v t * eigen J.F i t) = _
  rw [mul_sum]
  simp_rw [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  have hu' := Nat.pos_of_mem_divisors hu
  rw [multiples N u hu' (Z u),mul_sum]
  refine sum_congr rfl fun m _ => ?_
  dsimp [Z,v,coeffV,piece]
  rw [alpha_mul,Nat.mul_div_cancel_left _ hu']
  ring

def block (r N : ℕ) :=
  4 * ∑ u ∈ r.divisors, alpha J.D u * ∑ m ∈ support u N, ∑ n ∈ range N,
      piece J u m * (alpha J.D n * V J n) * trace J (r/u*m) n

theorem finite (H : Hecke) (r N : ℕ) (hr : 0 < r) :
    mean J.F (fun i => eigen J.F i r * (partialValue J i N)^2) = block J r N := by
  unfold block trace mean
  have e (i : Fin J.F.d) : eigen J.F i r * (partialValue J i N)^2 =
      (eigen J.F i r * partialValue J i N) * partialValue J i N := by ring
  simp_rw [e, insert J H _ N r hr,partialValue]
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  simp_rw [sum_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by unfold coeffV; ring

theorem equation_5_2 (H : External) (hh : Hecke) (a : sign J.F J.D = 1)
    (r : ℕ) (hr : 0 < r) :
    Tendsto (block J r) atTop (𝓝 (mean J.F (fun i => eigen J.F i r * (central J i)^2))) := by
  have h := tendsto_finset_sum (univ : Finset (Fin J.F.d))
    (fun i _ => (((limit J H a i).pow 2).const_mul (eigen J.F i r)).const_mul (weight J.F i))
  exact h.congr fun N => finite J hh r N hr

open scoped Classical

theorem square_character (D : Twist) (m : ℕ) :
    alpha D m ^ 2 = if IsUnit (m : ZMod D.q) then (1:ℝ)/m else 0 := by
  by_cases h : IsUnit (m : ZMod D.q)
  · have he : D.value m ^ 2 = 1 := by
      rw [Twist.value,← MulChar.pow_apply' D.χ (by norm_num : 2 ≠ (0 : ℕ)),
        D.quadratic,MulChar.one_apply h]
    rw [alpha,if_pos h,div_pow,Real.sq_sqrt (by positivity)]
    rcases sq_eq_one_iff.mp he with e|e <;> simp [e]
  · simp [alpha,Twist.value,h,D.χ.map_nonunit h]

theorem diagonal_term (u v m : ℕ) :
    alpha J.D u * (piece J u m * (alpha J.D (v*m) * V J (v*m))) =
    alpha J.D (u*v) * (if IsUnit (m : ZMod J.D.q)
      then V J (u*m) * V J (v*m) / m else 0) := by
  have e := square_character J.D m
  rw [piece,alpha_mul J.D v m,alpha_mul J.D u v]
  calc
    _ = alpha J.D u * alpha J.D v * V J (u*m) * V J (v*m) * alpha J.D m ^ 2 := by ring
    _ = _ := by rw [e]; split <;> ring

def diag (r N : ℕ) :=
  4 * alpha J.D r * ∑ u ∈ r.divisors, ∑ m ∈ support u N,
    if r/u*m < N ∧ IsUnit (m : ZMod J.D.q) then V J (u*m) * V J (r/u*m) / m else 0

def offSum (r N : ℕ) :=
  4 * ∑ u ∈ r.divisors, alpha J.D u * ∑ m ∈ support u N, ∑ n ∈ range N,
      piece J u m * (alpha J.D n * V J n) * off J (r/u*m) n

theorem split_trace (r N : ℕ) : block J r N = diag J r N + offSum J r N := by
  unfold block diag offSum off
  rw [mul_assoc (4:ℝ) (alpha J.D r),← mul_add]
  conv_rhs => rhs; lhs; rw [mul_sum]
  rw [← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun u hu => ?_
  rw [mul_sum]
  conv_rhs => lhs; rw [mul_sum]
  conv_rhs => rhs; rw [mul_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  simp_rw [mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero]
  simp only [sum_ite_eq',mem_range,mul_sub]
  have hd := diagonal_term J u (r/u) m
  rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hu).1,mul_ite,mul_zero] at hd
  by_cases hh : r/u*m < N
  · simp only [hh,true_and,if_true]
    linarith only [hd]
  · simp [hh]

end QuadraticTwists.Arithmetic.SecondStart
