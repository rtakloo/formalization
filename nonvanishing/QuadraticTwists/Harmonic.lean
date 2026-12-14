import QuadraticTwists.MixedSeries
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Section 10.1. Floor summation and conductor factors
The divisor convolution is summed at real cutoffs. The error inequality
has constant one and includes the omitted coefficients above the cutoff.
A second formulation uses a finite product containing the primes up to
the cutoff and all the forbidden primes.
-/
noncomputable section
open Real Finset Filter Topology
open scoped Classical
open QuadraticTwists.MixedSeries

namespace QuadraticTwists.Harmonic

/-- Mathlib's harmonic floor estimates, in the Icc convention. -/
theorem floor_bounds {t : ℝ} (ht : 1 ≤ t) :
    log t ≤ MixedSeries.harmonic t ∧ MixedSeries.harmonic t ≤ 1 + log t := by
  have he : MixedSeries.harmonic t = (_root_.harmonic ⌊t⌋₊ : ℝ) := by
    simp only [MixedSeries.harmonic,cut,harmonic_eq_sum_Icc,Rat.cast_sum,
      Rat.cast_inv,Rat.cast_natCast,one_div]
  rw [he]
  exact ⟨log_le_harmonic_floor _ (by linarith),harmonic_floor_le_one_add_log _ ht⟩

theorem floor_error {y d : ℝ} (hy : 1 ≤ y) (hd : 1 ≤ d) :
    |MixedSeries.harmonic (y/d) - log y| ≤ 1 + log d := by
  have yd : 0 < d := by linarith
  have h := log_nonneg hd
  by_cases hu : d ≤ y
  · have hb := floor_bounds ((one_le_div yd).mpr hu)
    rw [Real.log_div (by linarith) yd.ne'] at hb
    rw [abs_le]
    constructor <;> linarith
  · have he := empty_cut ((div_lt_one yd).mpr (lt_of_not_ge hu))
    rw [MixedSeries.harmonic,he,sum_empty,zero_sub,abs_neg,abs_of_nonneg (log_nonneg hy)]
    linarith [Real.log_le_log (by linarith : 0 < y) (le_of_not_ge hu)]

/-- Abstract tail estimate. The coefficient array need not be positive. -/
theorem error {ι : Type*} {y c s : ℝ} (hy : 1 ≤ y) (g d : ι → ℝ)
    (hd : ∀ i, 1 ≤ d i) (hc : HasSum g c)
    (hs : HasSum (fun i => g i * MixedSeries.harmonic (y / d i)) s)
    (hw : Summable fun i => |g i| * (1+log (d i))) :
    |s - c*log y| ≤ ∑' i, |g i| * (1+log (d i)) := by
  apply le_of_tendsto_of_tendsto' (hs.sub (hc.mul_right (log y))).abs hw.hasSum
  intro S
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  dsimp only
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (floor_error hy (hd i)) (abs_nonneg _)

/-- The explicit Dirichlet convolution of g with n ↦ 1/n at n ≥ 1. -/
def conv (g : ℕ → ℝ) (n : ℕ) := MixedSeries.h (fun a => (a:ℝ)*g a) n

theorem expansion (g : ℕ → ℝ) (n : ℕ) :
    conv g n = ∑ a ∈ cut n, if a ∣ n then g a / ((n:ℝ)/a) else 0 := by
  unfold conv MixedSeries.h coeff
  rw [sum_div]
  apply sum_congr rfl
  intro a _
  split
  · rw [div_div_eq_mul_div,mul_comm (g a)]
  · exact zero_div _

/-- The floor identity and the omitted tail are both handled inside
the sum over all natural numbers. -/
theorem estimate {y c : ℝ} (hy : 1 ≤ y) (g f : ℕ → ℝ) (hzero : g 0 = 0)
    (hf : ∀ i, 1 ≤ i → f i = conv g i)
    (hc : HasSum g c) (hw : Summable fun i => |g i| * (1+log (i:ℝ))) :
    |(∑ i ∈ cut y, f i) - c*log y| ≤ ∑' i, |g i| * (1+log (i:ℝ)) := by
  let d := fun i : ℕ => max (i:ℝ) 1
  have he (i : ℕ) : |g i| * (1+log (i:ℝ)) = |g i| * (1+log (d i)) := by
    by_cases hi : i = 0
    · simp [hi,hzero]
    have hi' : (1:ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
    rw [show d i = (i:ℝ) from max_eq_left hi']
  simp_rw [he] at hw ⊢
  apply error hy g d (fun _ => le_max_right _ _) hc _ hw
  have hmain : ∑ i ∈ cut y, f i = H (fun a => (a:ℝ)*g a) y :=
    sum_congr rfl fun i hi => hf i (mem_Icc.mp hi).1
  rw [hmain,expand_H]
  convert hasSum_sum_of_ne_finset_zero
    (s := cut y) (f := fun i => g i * MixedSeries.harmonic (y / d i)) ?_ using 1
  · apply sum_congr rfl
    intro a ha
    have hp := (bounds ha).1
    have hh : (1:ℝ) ≤ a := by exact_mod_cast (mem_Icc.mp ha).1
    rw [show d a = (a:ℝ) from max_eq_left hh,mul_div_cancel_left₀ _ hp.ne']
  · intro a ha
    by_cases hz : a = 0
    · simp [hz,hzero]
    have ht : y < a := lt_of_not_ge (fun h => ha (member (Nat.one_le_iff_ne_zero.mpr hz) h))
    have hu : y/d a < 1 :=
      (div_lt_one (by unfold d; positivity)).mpr (ht.trans_le (le_max_left _ _))
    simp [MixedSeries.harmonic,empty_cut hu]

/-- Finite Euler product for the convolution coefficients. At allowed
primes the coefficients of z and z² are opposites. -/
def factor (p : ℝ) (bad : Prop) (k : Fin 3) : ℝ :=
  if k.val = 0 then 1 else
    if bad then (if k.val = 1 then -1/p else 0)
    else if k.val = 1 then 1/(p*(p-1)) else -1/(p*(p-1))


theorem factor_polynomial (p z : ℝ) (hp : 2 ≤ p) (bad : Prop) :
    ∑ k : Fin 3, factor p bad k * z^k.val =
    (1-z/p) * (if bad then 1 else 1+z/(p-1)) := by
  have h₁ : 0 < p := by linarith
  have h₂ : 0 < p-1 := by linarith
  by_cases h : bad <;> norm_num [Fin.sum_univ_succ,factor,h] <;> field_simp <;> ring

theorem sum_factor (p : ℝ) (bad : Prop) :
    ∑ k : Fin 3, factor p bad k = if bad then 1-1/p else 1 := by
  by_cases h : bad <;> norm_num [Fin.sum_univ_succ,factor,h,div_eq_mul_inv,mul_inv]
  ring

def weight (p : ℝ) (bad : Prop) := if bad then 1+1/p else 1+2/(p*(p-1))
def moment (p : ℝ) (bad : Prop) :=
  if bad then log p/p else 3*log p/(p*(p-1))

theorem sum_abs (p : ℝ) (hp : 2 ≤ p) (bad : Prop) :
    ∑ k : Fin 3, |factor p bad k| = weight p bad := by
  have h₁ : 0 < p := by linarith
  have h₂ : 0 < p-1 := by linarith
  by_cases h : bad <;>
    norm_num [Fin.sum_univ_succ,factor,h,weight,div_eq_mul_inv,mul_inv,abs_inv,abs_div,abs_mul,abs_of_pos h₁,abs_of_pos h₂]
  ring

theorem sum_abs_log (p : ℝ) (hp : 2 ≤ p) (bad : Prop) :
    ∑ k : Fin 3, |factor p bad k| * (k.val * log p) = moment p bad := by
  have h₁ : 0 < p := by linarith
  have h₂ : 0 < p-1 := by linarith
  by_cases h : bad <;>
    norm_num [Fin.sum_univ_succ,factor,h,moment,div_eq_mul_inv,mul_inv,abs_inv,abs_div,abs_mul,abs_of_pos h₁,abs_of_pos h₂] <;>
    ring

variable {ι : Type*} [Fintype ι] (p : ι → ℝ) (bad : ι → Prop)

def g (z : ι → Fin 3) := ∏ i, factor (p i) (bad i) (z i)
def d (z : ι → Fin 3) := ∏ i, (p i)^(z i).val
def c := ∏ i, if bad i then 1-1/p i else 1
def A := ∏ i, weight (p i) (bad i)
def R := ∑ i, moment (p i) (bad i)

theorem total : ∑ z, g p bad z = c p bad := by
  unfold c
  simp_rw [← sum_factor,Fintype.prod_sum]
  rfl

variable (hp : ∀ i, 2 ≤ p i)
include hp

theorem d_ge (z : ι → Fin 3) : 1 ≤ d p z := by
  unfold d
  rw [show (1:ℝ) = ∏ _i : ι, (1:ℝ) by simp]
  exact Finset.prod_le_prod (fun _ _ => zero_le_one) (fun i _ => one_le_pow₀ (by linarith [hp i]))

theorem sum_absolute : ∑ z, |g p bad z| = A p bad := by
  unfold A g
  have he (i) := sum_abs (p i) (hp i) (bad i)
  simp_rw [← he,Fintype.prod_sum,Finset.abs_prod]

omit [Fintype ι] in
theorem one_weight (i : ι) : 1 ≤ weight (p i) (bad i) := by
  have h₁ : 0 < p i := by linarith [hp i]
  have h₂ : 0 < p i-1 := by linarith [hp i]
  unfold weight
  split <;> exact le_add_of_nonneg_right (by positivity)

omit [Fintype ι] in
theorem moment_nonneg (i : ι) : 0 ≤ moment (p i) (bad i) := by
  have h₁ : 0 < p i := by linarith [hp i]
  have h₂ : 0 < p i-1 := by linarith [hp i]
  have h₃ := log_nonneg (by linarith [hp i] : 1 ≤ p i)
  unfold moment
  split <;> positivity

theorem one_moment (i : ι) :
    ∑ z : ι → Fin 3, |g p bad z| * ((z i).val * log (p i)) ≤
      A p bad * moment (p i) (bad i) := by
  let w := fun (j : ι) (k : Fin 3) => |factor (p j) (bad j) k|
  let f := fun j k => w j k * (if j = i then ((k.val:ℝ)*log (p i)) else 1)
  have he : ∑ z : ι → Fin 3, |g p bad z| * ((z i).val * log (p i)) =
      ∏ j, ∑ k, f j k := by
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun z _ => ?_
    unfold f g w
    rw [Finset.abs_prod,prod_mul_distrib]
    simp
  rw [he]
  unfold A
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul univ
    (fun j => weight (p j) (bad j)) (mem_univ i)]
  have he' : ∏ j ∈ univ.erase i, ∑ k, f j k =
      ∏ j ∈ univ.erase i, weight (p j) (bad j) := by
    apply prod_congr rfl
    intro j hj
    have hji := (mem_erase.mp hj).1
    simpa only [f,w,if_neg hji,mul_one] using sum_abs (p j) (hp j) (bad j)
  rw [he',show ∑ k, f i k = moment (p i) (bad i) by
    simpa only [f,w,if_pos rfl] using sum_abs_log (p i) (hp i) (bad i)]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (prod_nonneg fun j _ => zero_le_one.trans (one_weight p bad hp j))
       (one_weight p bad hp i)) (moment_nonneg p bad hp i)

theorem log_norm :
    (∑ z, |g p bad z| * (1+log (d p z))) ≤ A p bad * (1+R p bad) := by
  have he (z : ι → Fin 3) : log (d p z) = ∑ i, (z i).val * log (p i) := by
    rw [d,Real.log_prod _ _ (fun i _ => pow_ne_zero _ (by linarith [hp i]))]
    exact sum_congr rfl fun i _ => Real.log_pow _ _
  simp_rw [he,mul_add,mul_one,mul_sum]
  rw [sum_add_distrib,sum_absolute p bad hp, sum_comm,R,mul_sum]
  exact add_le_add le_rfl (sum_le_sum fun i _ => one_moment p bad hp i)


/-- Split point u = log(3Q). At primes ≤ u the first two bounds below
are the logarithmic product and logarithmically weighted Mertens bounds.
The last bound follows from absolute convergence over all integers ≥ 2. -/
def smallP (u q : ℝ) := if q ≤ u then -log (1-1/q) else 0
def smallR (u q : ℝ) := if q ≤ u then log q/q else 0
def convCost (q : ℝ) := (2+3*log q)/(q*(q-1))
def ℒ (u : ℝ) := 1+log u

structure Mertens (p : ι → ℝ) (u M : ℝ) : Prop where
  split : 1 ≤ u
  const : 1 ≤ M
  product : ∑ i, smallP u (p i) ≤ log (M*ℒ u)
  weighted : ∑ i, smallR u (p i) ≤ M*ℒ u
  absolute : ∑ i, convCost (p i) ≤ M

variable {u M : ℝ}
omit hp [Fintype ι] in
theorem split_point {q : ℝ} (hq : 2 ≤ q) (hu : 1 ≤ u) (r : Prop) :
    -(log (if r then 1-1/q else 1)) ≤
        smallP u q + 4/u * (if r then log q else 0) ∧
    moment q r ≤ smallR u q + (1/u)*(if r then log q else 0) + convCost q ∧
    log (weight q r) ≤ -(log (if r then 1-1/q else 1)) + convCost q := by
  have hp : 0 < q := by linarith
  have hm : 0 < q-1 := by linarith
  have hl : 0 ≤ log q := log_nonneg (by linarith)
  have hu' : 0 < u := by linarith
  have ht : 0 < 1-1/q := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  have hs : 0 ≤ -log (1-1/q) := neg_nonneg.mpr
    (log_nonpos ht.le (sub_le_self _ (by positivity)))
  have hc : 0 ≤ convCost q := by unfold convCost; positivity
  have hr : 0 ≤ smallR u q := by unfold smallR; split <;> positivity
  have hsp : 0 ≤ smallP u q := by unfold smallP; split <;> first | assumption | exact le_rfl
  by_cases h : r
  · simp only [h,ite_true,moment,weight]
    refine ⟨?_,?_,?_⟩
    · by_cases hb : q ≤ u
      · rw [smallP,if_pos hb]
        exact le_add_of_nonneg_right (by positivity)
      rw [smallP,if_neg hb,zero_add]
      have hb' : 1/2 ≤ log q := by linarith [Real.log_two_gt_d9,Real.log_le_log (by norm_num : (0:ℝ)<2) hq]
      have hi := Real.one_sub_inv_le_log_of_pos ht
      calc
        _ ≤ (1-1/q)⁻¹-1 := by linarith
        _ = 1/(q-1) := by field_simp
        _ ≤ 2/u := by rw [div_le_div_iff₀ hm hu']; linarith
        _ ≤ _ := by rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hu']; linarith
    · by_cases hb : q ≤ u
      · rw [smallR,if_pos hb]
        exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right hc)
      rw [smallR,if_neg hb,zero_add,one_div,inv_mul_eq_div]
      exact (div_le_div_of_nonneg_left hl hu' (le_of_not_ge hb)).trans (le_add_of_nonneg_right hc)
    · have he : log (1+1/q) + log (1-1/q) ≤ 0 := by
        rw [← Real.log_mul (by positivity) ht.ne']
        apply Real.log_nonpos (by positivity)
        nlinarith [sq_nonneg (1/q)]
      linarith
  · simp only [h,ite_false,moment,weight,log_one,neg_zero,mul_zero,add_zero]
    refine ⟨hsp,?_,?_⟩
    · exact le_add_of_nonneg_of_le hr
        (div_le_div_of_nonneg_right (by linarith) (by positivity : 0 ≤ q*(q-1)))
    · have hu₁ := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1+2/(q*(q-1)))
      rw [zero_add]
      unfold convCost
      exact le_trans (by linarith : log (1+2/(q*(q-1))) ≤ 2/(q*(q-1)))
        (div_le_div_of_nonneg_right (by linarith) (by positivity))

variable (H : Mertens p u M)
  (Q : ∑ i, (if bad i then log (p i) else 0) ≤ u)
include H Q

theorem global_bounds :
    -log (c p bad) ≤ log (M*ℒ u)+4 ∧
    R p bad ≤ M*ℒ u + 1 + M ∧ log (A p bad) ≤ -log (c p bad) + M := by
  have hu := H.split
  have hu' : 0 < u := by linarith
  have hq (i : ι) : 0 < (if bad i then 1-1/p i else 1) := by
    split
    · have hp' : 0 < p i := by linarith [hp i]
      exact sub_pos.mpr ((div_lt_one hp').mpr (by linarith [hp i]))
    exact zero_lt_one
  rw [c,Real.log_prod _ _ (fun i _ => (hq i).ne'),← sum_neg_distrib,R,A,
    Real.log_prod _ _ (fun i _ => (zero_lt_one.trans_le (one_weight p bad hp i)).ne')]
  have hs (i : ι) := split_point (hp i) hu (bad i)
  refine ⟨?_,?_,?_⟩
  · refine (sum_le_sum (s := univ) (fun i _ => (hs i).1)).trans ?_
    rw [sum_add_distrib,← mul_sum]
    exact add_le_add H.product ((mul_le_mul_of_nonneg_left Q
      (by positivity : 0 ≤ 4/u)).trans_eq (by field_simp))
  · refine (sum_le_sum (s := univ) (fun i _ => (hs i).2.1)).trans ?_
    rw [sum_add_distrib,sum_add_distrib,← mul_sum]
    exact add_le_add (add_le_add H.weighted ((mul_le_mul_of_nonneg_left Q
      (by positivity : 0 ≤ 1/u)).trans_eq (by field_simp))) H.absolute
  · refine (sum_le_sum (s := univ) (fun i _ => (hs i).2.2)).trans ?_
    rw [sum_add_distrib]
    exact add_le_add le_rfl H.absolute


theorem c_lower : 1/(M*exp 4*ℒ u) ≤ c p bad := by
  have hu := H.split
  have hm := H.const
  have h₁ : 0 < ℒ u := by unfold ℒ; linarith [log_nonneg hu]
  have h₂ : 0 < M := by linarith
  have hc : 0 < c p bad := by
    unfold c
    apply prod_pos
    intro i _
    split
    · have h₃ : 0 < p i := by linarith [hp i]
      exact sub_pos.mpr ((div_lt_one h₃).mpr (by linarith [hp i]))
    exact zero_lt_one
  have hb := Real.exp_le_exp.mpr (global_bounds p bad hp H Q).1
  rw [Real.exp_neg,Real.exp_log hc,Real.exp_add,Real.exp_log (by positivity)] at hb
  rw [one_div,mul_right_comm]
  exact inv_le_comm₀ (by positivity) hc |>.mpr hb

def K (M : ℝ) := M*exp (4+M)*(2+2*M)

theorem norm_bound :
    (∑ z, |g p bad z| * (1+log (d p z))) ≤ K M * (ℒ u)^2 := by
  have hu := H.split
  have hm := H.const
  have h₁ : 1 ≤ ℒ u := by unfold ℒ; linarith [log_nonneg hu]
  have h₂ : 0 < M := by linarith
  have h₃ : 0 < ℒ u := by linarith
  have he : 0 < A p bad := prod_pos (fun i _ => zero_lt_one.trans_le (one_weight p bad hp i))
  obtain ⟨ha,hr,ht⟩ := global_bounds p bad hp H Q
  have hA : A p bad ≤ (M * ℒ u)*exp (4+M) := by
    have hh := Real.exp_le_exp.mpr (show log (A p bad) ≤ log (M*ℒ u)+(4+M) by linarith)
    rwa [Real.exp_log he,Real.exp_add,Real.exp_log (by positivity)] at hh
  have hR : 1+R p bad ≤ (2+2*M)*ℒ u := by
    nlinarith only [hr,hm,h₁]
  have hn : 0 ≤ R p bad := sum_nonneg fun i _ => moment_nonneg p bad hp i
  exact (log_norm p bad hp).trans ((mul_le_mul hA hR (by positivity) (by positivity)).trans_eq
    (by unfold K;ring))

/-- Finite Euler form of (10.1) with real cutoff y. -/
theorem floor_model {y : ℝ} (hy : 1 ≤ y) :
    |(∑ z, g p bad z * MixedSeries.harmonic (y/d p z)) - c p bad * log y| ≤
      K M * (ℒ u)^2 := by
  have hf := error hy (g p bad) (d p) (d_ge p hp)
    ((total p bad) ▸ hasSum_fintype (g p bad))
    (hasSum_fintype (fun z => g p bad z * MixedSeries.harmonic (y/d p z)))
    (hasSum_fintype _).summable
  rw [tsum_fintype] at hf
  exact hf.trans (norm_bound p bad hp H Q)

omit hp H Q in
/-- The normalized squarefree local coefficient n μ²(n)/φ(n) with
the forbidden-prime indicator, at a prime of valuation r. -/
def localWeight (p : ℝ) (bad : Prop) (r : ℕ) :=
  if r = 0 then 1 else if bad ∨ 2 ≤ r then 0 else p/(p-1)

omit hp H Q in
theorem local_convolution {q : ℝ} (hq : 2 ≤ q) (r : ℕ) (bad : Prop) :
    ∑ k : Fin 3, (if k.val ≤ r then factor q bad k * q^k.val else 0) =
      localWeight q bad r := by
  have h₁ : 0 < q := by linarith
  have h₂ : 0 < q-1 := by linarith
  match r with
  | 0 => norm_num [Fin.sum_univ_succ,factor,localWeight]
  | 1 =>
    by_cases hh : bad <;> norm_num [Fin.sum_univ_succ,factor,localWeight,hh] <;> field_simp
    ring
  | n+2 =>
    by_cases hh : bad <;> norm_num [Fin.sum_univ_succ,factor,localWeight,hh] <;> field_simp
    ring


omit H Q in
theorem local_to_global (r : ι → ℕ) :
    ∏ i, localWeight (p i) (bad i) (r i) =
      ∑ z : ι → Fin 3, if ∀ i, (z i).val ≤ r i then g p bad z * d p z else 0 := by
  have he (i) := local_convolution (hp i) (r i) (bad i)
  simp_rw [← he]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro z _
  by_cases hh : ∀ i, (z i).val ≤ r i
  · rw [if_pos hh,g,d,← prod_mul_distrib]
    exact prod_congr rfl fun i _ => if_pos (hh i)
  · rw [if_neg hh]
    obtain ⟨i,hi⟩ := not_forall.mp hh
    exact prod_eq_zero (mem_univ i) (if_neg hi)

omit hp H Q in
theorem multiples {y : ℝ} {a : ℕ} (ha : 1 ≤ a) :
    ∑ n ∈ cut y, (if a ∣ n then (a:ℝ)/n else 0) = MixedSeries.harmonic (y/a) := by
  rw [← sum_filter,MixedSeries.harmonic]
  have hp : 0 < (a:ℝ) := by exact_mod_cast ha
  symm
  apply sum_bij (fun b _ => a*b)
  · intro b hb
    refine mem_filter.mpr ⟨member (Nat.mul_pos ha (mem_Icc.mp hb).1) ?_,dvd_mul_right _ _⟩
    rw [Nat.cast_mul,mul_comm]
    exact (le_div_iff₀ hp).mp (bounds hb).2
  · intro b _ c' _ h
    exact Nat.eq_of_mul_eq_mul_left ha h
  · intro i hi
    obtain ⟨hi,b,rfl⟩ := mem_filter.mp hi
    refine ⟨b,member (Nat.pos_of_mul_pos_left (mem_Icc.mp hi).1) ?_,rfl⟩
    rw [le_div_iff₀ hp,mul_comm,← Nat.cast_mul]
    exact (bounds hi).2
  · intro b hb
    have hh := (bounds hb).1
    rw [Nat.cast_mul]
    field_simp

/-- H_Q evaluated by the prime valuations of each n in the cutoff.
N maps an exponent vector to its integer product. The divisibility
hypothesis is precisely the prime factorization criterion. -/
theorem valuation_bound {y : ℝ} (hy : 1 ≤ y) (r : ℕ → ι → ℕ)
    (N : (ι → Fin 3) → ℕ) (hN : ∀ z, (N z:ℝ) = d p z)
    (hd : ∀ n ∈ cut y, ∀ z : ι → Fin 3, N z ∣ n ↔ ∀ i, (z i).val ≤ r n i) :
    |(∑ n ∈ cut y, (∏ i, localWeight (p i) (bad i) (r n i))/(n:ℝ)) - c p bad * log y| ≤
      K M * (ℒ u)^2 := by
  have he (n : ℕ) (hn : n ∈ cut y) :
      (∏ i, localWeight (p i) (bad i) (r n i))/(n:ℝ) =
      ∑ z, g p bad z * (if N z ∣ n then (N z:ℝ)/n else 0) := by
    rw [local_to_global p bad hp,Finset.sum_div]
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : N z ∣ n
    · rw [if_pos ((hd n hn z).mp hz),if_pos hz,hN z,mul_div_assoc]
    rw [if_neg (mt (hd n hn z).mpr hz),if_neg hz,zero_div,mul_zero]
  rw [sum_congr rfl he,sum_comm]
  have hn (z) : 1 ≤ N z := by
    have h : 1 ≤ (N z:ℝ) := by rw [hN]; exact d_ge p hp _
    exact_mod_cast h
  have hs (z) : ∑ n ∈ cut y, g p bad z * (if N z ∣ n then (N z:ℝ)/n else 0) =
      g p bad z * MixedSeries.harmonic (y/d p z) := by
    rw [← Finset.mul_sum,multiples (hn z),hN]
  rw [sum_congr rfl (fun z _ => hs z)]
  exact floor_model p bad hp H Q hy

omit H Q in
theorem conductor_split {q : ℝ}
    (hprod : ∏ i, (if bad i then p i else 1) = q) :
    ∑ i, (if bad i then log (p i) else 0) ≤ log (3*q) := by
  have hi (i : ι) : 0 < (if bad i then p i else 1) := by
    split <;> linarith [hp i]
  have hq : 0 < q := hprod ▸ prod_pos (fun i _ => hi i)
  have he : ∑ i, (if bad i then log (p i) else 0) = log q := by
    rw [← hprod,Real.log_prod _ _ (fun i _ => (hi i).ne')]
    exact sum_congr rfl fun i _ => by split <;> simp
  rw [he]
  exact Real.log_le_log hq (by linarith)

end QuadraticTwists.Harmonic

