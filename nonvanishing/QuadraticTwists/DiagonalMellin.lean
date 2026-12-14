import QuadraticTwists.MellinBounds
import Mathlib.Data.Nat.Factorization.Basic

/-! # Diagonal Mellin sum in §5 after recovering the complementary weight -/
noncomputable section
open Real Finset Filter MeasureTheory
open scoped Classical
namespace QuadraticTwists.Arithmetic.DiagonalMellin
open Sieve TraceError Functional MellinBounds

def term (J : Instance) (u m : ℕ) :=
  if IsUnit (m : ZMod J.D.q) then V J (u*m) / (m:ℝ) else 0

def prime (p : ℕ) (z : ℂ) := 1 - (p:ℂ)^(-1-z)
def removed (q : ℕ) (z : ℂ) := ∏ p ∈ q.primeFactors, prime p z
def corr (p : ℕ) := Real.log p / ((p:ℝ)-1)

/-- Polynomial growth on the strip from a to 2. -/
def polygrowth (F : ℂ → ℂ) (a : ℝ) : Prop :=
  ∃ C : ℝ, ∃ j : ℕ, 0 ≤ C ∧ ∀ z : ℂ, z.re ∈ Set.Icc a 2 → ‖F z‖ ≤ C*(1+‖z‖^j)

def unitCoeff (q n : ℕ) : ℂ := if IsUnit (n : ZMod q) then 1 else 0

/-- The classical data of Z(z) = z ζ(1+z), with the removable value at zero.
Only the ordinary Dirichlet series of zeta is required in Re(1+z) > 1. -/
structure Zeta where
  Z : ℂ → ℂ
  value : Z 0 = 1
  derivative : HasDerivAt Z (euler : ℂ) 0
  entire : Differentiable ℂ Z
  growth : ∀ a : ℝ, a < 0 → polygrowth Z a
  series : ∀ z : ℂ, 0 < z.re → HasSum (LSeries.term 1 (1+z)) (Z z / z)

def accepted (S : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ S, ¬p ∣ n

def sift (S : Finset ℕ) (z : ℂ) (n : ℕ) :=
  if accepted S n then LSeries.term 1 (1+z) n else 0

theorem accept_mul {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    {p : ℕ} (hp : Nat.Prime p) (hn : p ∉ S) (m : ℕ) :
    accepted S (p*m) ↔ accepted S m := by
  constructor
  · exact fun h q hq hd => h q hq (dvd_mul_of_dvd_right hd p)
  · intro h q hq hd
    rcases (hs q hq).dvd_mul.mp hd with h₁|h₂
    · rcases (Nat.dvd_prime hp).mp h₁ with he|he
      · exact (hs q hq).ne_one he
      · exact hn (he ▸ hq)
    exact h q hq h₂

theorem sift_mul {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    {p : ℕ} (hp : Nat.Prime p) (hn : p ∉ S) (z : ℂ) (m : ℕ) :
    sift S z (p*m) = (p:ℂ)^(-1-z) * sift S z m := by
  by_cases hm : m = 0
  · simp [sift,hm]
  unfold sift
  simp only [accept_mul hs hp hn]
  split
  · rw [LSeries.term_of_ne_zero (Nat.mul_ne_zero hp.ne_zero hm),LSeries.term_of_ne_zero hm]
    have he : ((p*m:ℕ):ℂ) = ((p:ℝ):ℂ) * ((m:ℝ):ℂ) := by push_cast; rfl
    rw [he,Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      show (-1-z:ℂ) = -(1+z) by ring,Complex.cpow_neg]
    simp only [Pi.one_apply,Complex.ofReal_natCast,one_div,mul_inv]
  · simp

theorem sift_series (Z : Zeta) (z : ℂ) (hz : 0 < z.re)
    (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    HasSum (sift S z) ((∏ p ∈ S, prime p z) * (Z.Z z/z)) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty,one_mul]
    exact (Z.series z hz).congr_fun fun n => by simp [sift,accepted]
  | @insert p S hn ih =>
    have hp := hs p (mem_insert_self p _)
    have hs' : ∀ q ∈ S, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have h₁ := ih hs'
    let F := fun n => if p ∣ n then sift S z n else 0
    have hi : Function.Injective (fun n => p*n) := fun m n h => Nat.eq_of_mul_eq_mul_left hp.pos h
    have ho : ∀ n, n ∉ Set.range (fun t => p*t) → F n = 0 := by
      intro n hn'
      exact if_neg (fun ⟨t,h⟩ => hn' ⟨t,h.symm⟩)
    have h₂ : HasSum F ((p:ℂ)^(-1-z) * ((∏ q ∈ S, prime q z) * (Z.Z z/z))) := by
      apply (hi.hasSum_iff ho).mp
      apply (h₁.mul_left _).congr_fun
      intro n
      simp only [Function.comp_apply,F,dvd_mul_right,if_true,sift_mul hs' hp hn]
    rw [prod_insert hn,prime,sub_mul,one_mul,sub_mul,mul_assoc]
    apply (h₁.sub h₂).congr_fun
    intro n
    simp only [F,sift,accepted,Finset.forall_mem_insert]
    by_cases h : p ∣ n <;> simp [h]

theorem Zeta.principal (Z : Zeta) (q : ℕ) (hq : 0 < q) (z : ℂ) (hz : 0 < z.re) :
    HasSum (LSeries.term (unitCoeff q) (1+z)) (removed q z * (Z.Z z / z)) := by
  apply (sift_series Z z hz q.primeFactors (fun _ h => (Nat.mem_primeFactors.mp h).1)).congr_fun
  intro n
  by_cases hn : n = 0
  · simp [hn,sift]
  have he : accepted q.primeFactors n ↔ IsUnit (n : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    constructor
    · intro h
      by_contra hc
      obtain ⟨p,hp,hd,hq'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      exact h p (Nat.mem_primeFactors.mpr ⟨hp,hq',hq.ne'⟩) hd
    · intro h p hp hd
      have ht := Nat.mem_primeFactors.mp hp
      exact Nat.not_coprime_of_dvd_of_dvd ht.1.one_lt hd ht.2.1 h
  simp only [sift,he,LSeries.term_of_ne_zero hn,unitCoeff,Pi.one_apply,ite_div,zero_div]

/-- Gaussian contour shift for a double pole, oriented upwards.
The Gaussian is included in verticalAt and has derivative zero at zero. -/
def Shift : Prop :=
  ∀ (a : ℝ) (F : ℂ → ℂ), a < 0 →
    (∀ z : ℂ, z.re ∈ Set.Icc a 2 → DifferentiableAt ℂ F z) →
    polygrowth F a →
    verticalAt 2 (fun z => F z / z) - verticalAt a (fun z => F z / z) = deriv F 0

structure Inputs : Prop where
  zeta : Nonempty Zeta
  shift : Shift

theorem prime_deriv {p : ℕ} (hp : Nat.Prime p) :
    HasDerivAt (prime p) (prime p 0 * (corr p : ℂ)) 0 := by
  have h0 : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h1 : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  have h := (((hasDerivAt_id' (0:ℂ)).const_sub (-1)).const_cpow
    (Or.inl h0)).const_sub 1
  have he : prime p 0 * (corr p : ℂ) = -((p:ℂ)^(-1-(0:ℂ))*Complex.log p * (-1)) := by
    rw [prime,corr,Complex.ofReal_div,Complex.ofReal_log (by positivity)]
    simp only [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_natCast,sub_zero,Complex.cpow_neg_one]
    field_simp
    ring
  rw [he]
  exact h

theorem factors_deriv (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    HasDerivAt (fun z => ∏ p ∈ S, prime p z)
      ((∏ p ∈ S, prime p 0) * ((∑ p ∈ S, corr p : ℝ):ℂ)) 0 := by
  induction S using Finset.induction_on with
  | empty => simp; exact hasDerivAt_const _ _
  | @insert a S ha ih =>
    have hd := (prime_deriv (hs a (mem_insert_self a S))).mul
      (ih (fun p h => hs p (mem_insert_of_mem h)))
    simp only [prod_insert ha,sum_insert ha,Complex.ofReal_add]
    convert hd using 1
    ring

theorem removed_zero (D : Twist) : removed D.q 0 = (cq D:ℂ) := by
  have h := congrArg (fun r : ℚ => (r:ℂ)) (Nat.totient_eq_mul_prod_factors D.q)
  push_cast at h
  simp only [cq,Complex.ofReal_div,Complex.ofReal_natCast,h]
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr D.positive.ne')]
  simp only [removed,prime,sub_zero,Complex.cpow_neg_one]

theorem gamma_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt Complex.Gamma ((deriv Real.Gamma x : ℝ) : ℂ) (x:ℂ) := by
  have hc := (Complex.differentiableAt_Gamma (x:ℂ) (by
    intro m hm
    have he := congrArg Complex.re hm
    simp only [Complex.ofReal_re,Complex.neg_re,Complex.natCast_re] at he
    linarith [Nat.cast_nonneg (α := ℝ) m])).hasDerivAt
  have hr := (Real.differentiableAt_Gamma (s := x) (by
    intro m hm
    linarith [Nat.cast_nonneg (α := ℝ) m])).hasDerivAt.ofReal_comp
  rw [show (fun y : ℝ => (Real.Gamma y : ℂ)) = (fun y : ℝ => Complex.Gamma y) from
    funext fun y => (Complex.Gamma_ofReal y).symm] at hr
  rw [hr.unique hc.comp_ofReal]
  exact hc

variable (J : Instance)
theorem factor_deriv {u : ℕ} (hu : 0 < u) :
    HasDerivAt (factor J u)
      ((deriv Real.Gamma (ell J) / Real.Gamma (ell J) +
       Real.log (base J) - Real.log u : ℝ) : ℂ) 0 := by
  have hb : (base J:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (base_pos J).ne'
  have he : ((u:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_pos.mpr hu).ne'
  have hg := gamma_deriv (ell_pos J)
  have hi := hasDerivAt_id' (0:ℂ)
  have hg' : HasDerivAt (fun z : ℂ => Complex.Gamma ((ell J:ℂ)+z))
      ((deriv Real.Gamma (ell J) : ℝ):ℂ) 0 := by
    have hg'' : HasDerivAt Complex.Gamma ((deriv Real.Gamma (ell J) : ℝ):ℂ)
        ((ell J:ℂ)+(0:ℂ)) := by simpa using hg
    simpa only [Function.comp_def,mul_one] using hg''.comp (0:ℂ) (hi.const_add (ell J:ℂ))
  have h := (((hi.const_cpow (Or.inl hb)).mul hg').div_const (Complex.Gamma (ell J))).div
    (hi.const_cpow (Or.inl he)) (by simp)
  rw [funext (factor_form J u)]
  convert h using 1
  rw [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_div,
      Complex.ofReal_log (base_pos J).le,Complex.ofReal_log (Nat.cast_nonneg _)]
  have hh := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (ell_pos J)).ne'
  simp only [Complex.cpow_zero,add_zero,Complex.Gamma_ofReal]
  field_simp
  ring

def numerator (Z : Zeta) (u : ℕ) (z : ℂ) :=
  factor J u z * removed J.D.q z * Z.Z z

theorem residue (Z : Zeta) {u : ℕ} (hu : 0 < u) :
    deriv (numerator J Z u) 0 = ((cq J.D * (Cq J - Real.log u) : ℝ):ℂ) := by
  have hr : HasDerivAt (removed J.D.q)
      (removed J.D.q 0 * ((∑ p ∈ J.D.q.primeFactors, corr p : ℝ):ℂ)) 0 :=
    factors_deriv _ (fun _ h => (Nat.mem_primeFactors.mp h).1)
  unfold numerator
  rw [(((factor_deriv J hu).mul hr).mul Z.derivative).deriv]
  rw [factor_zero,removed_zero,Z.value,Cq,twice_ell,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  unfold corr base
  push_cast
  ring

theorem prime_bound {p m : ℕ} (hp : Nat.Prime p) (hm : 0 < m)
    (z : ℂ) (hz : -(m:ℝ) ≤ z.re) : ‖prime p z‖ ≤ (p:ℝ)^m := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₀ : (0:ℝ) < p := by linarith
  have h₁ : (1:ℝ) ≤ p := by linarith
  replace hz : -1-z.re ≤ ((m-1 : ℕ):ℝ) := by
    rw [Nat.cast_sub hm,Nat.cast_one]; linarith
  refine (norm_sub_le (1:ℂ) _).trans ?_
  have hn : ‖(p:ℂ)^(-1-z)‖ = (p:ℝ)^(-1-z.re) := by
    have h := Complex.norm_cpow_eq_rpow_re_of_pos h₀ (-1-z)
    simpa using h
  rw [norm_one,hn]
  have hh := Real.rpow_le_rpow_of_exponent_le h₁ hz
  rw [Real.rpow_natCast] at hh
  have h₃ : (p:ℝ)^m = (p:ℝ)^(m-1) * p := by rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [h₃]
  nlinarith [one_le_pow₀ h₁ (n := m-1)]

theorem removed_bound {m : ℕ} (hm : 0 < m) (z : ℂ) (hz : -(m:ℝ) ≤ z.re) :
    ‖removed J.D.q z‖ ≤ (J.D.q:ℝ)^m := by
  unfold removed
  rw [norm_prod]
  apply le_trans (prod_le_prod (fun _ _ => norm_nonneg _)
    (fun _ h => prime_bound (Nat.mem_primeFactors.mp h).1 hm z hz))
  rw [prod_pow,← Nat.cast_prod]
  exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr
    (Nat.le_of_dvd J.D.positive (Nat.prod_primeFactors_dvd J.D.q))) m

theorem removed_diff (q : ℕ) : Differentiable ℂ (removed q) := by
  unfold removed
  apply Differentiable.finset_prod
  intro p hp
  have h : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero
  intro z
  exact DifferentiableAt.const_sub (DifferentiableAt.const_cpow
    (differentiableAt_id.const_sub (-1)) (Or.inl h)) 1


def verticalSum (Z : Zeta) (u : ℕ) (a : ℝ) :=
  verticalAt a (fun z => numerator J Z u z / z)

def integrand (u : ℕ) (t : ℝ) := g (s t) * factor J u (s t)

def packet (u m : ℕ) (t : ℝ) :=
  integrand J u t * LSeries.term (unitCoeff J.D.q) (1+s t) m

def major (q : ℕ) := LSeries.term (unitCoeff q) (1+s 0)

theorem packet_sum (Z : Zeta) (u : ℕ) (t : ℝ) :
    HasSum (fun m => packet J u m t) (g (s t) * (numerator J Z u (s t) / s t)) := by
  have hs := (Z.principal J.D.q J.D.positive (s t) (by rw [s_re];norm_num)).mul_left
    (integrand J u t)
  convert hs using 1
  unfold numerator integrand
  ring

theorem packet_norm (u m : ℕ) (t : ℝ) :
    ‖packet J u m t‖ = ‖integrand J u t‖ * ‖major J.D.q m‖ := by
  simp only [packet,major,norm_mul,LSeries.norm_term_eq,Complex.add_re,s_re]

theorem packet_integral (u : ℕ) (m : ℕ) :
    (∫ t : ℝ, packet J u m t) = (term J u m:ℂ) := by
  by_cases hm : m = 0
  · simp [hm,packet,term]
  have he : ((u*m:ℕ):ℂ) = ((u:ℝ):ℂ) * ((m:ℝ):ℂ) := by push_cast; rfl
  by_cases h : IsUnit (m : ZMod J.D.q)
  · rw [term,if_pos h,Complex.ofReal_div,real_weight,weightAt,← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    rw [packet,LSeries.term_of_ne_zero hm,unitCoeff,if_pos h,integrand,MellinBounds.factor,
        Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hm),Complex.cpow_one]
    dsimp only
    rw [kernel,he,
        Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    simp only [Complex.ofReal_natCast]
    ring
  · simp [term,h,packet,LSeries.term_of_ne_zero hm,unitCoeff]

theorem sum_vertical (Z : Zeta) {u : ℕ} (hu : 0 < u) :
    HasSum (fun m => (term J u m:ℂ)) (verticalSum J Z u 2) := by
  have hk : Integrable (integrand J u) := by
    simpa only [integrand,s,line,Complex.ofReal_ofNat] using
      line_integrable J hu (a := 2) (by norm_num) (by linarith [ell_pos J])
  have hi (m : ℕ) : Integrable (packet J u m) := by
    have hc : Continuous (fun t => LSeries.term (unitCoeff J.D.q) (1+s t) m) := by
      by_cases hm : m = 0
      · simp [hm,continuous_const]
      · simp_rw [LSeries.term_of_ne_zero hm,Complex.cpow_def_of_ne_zero
          (Nat.cast_ne_zero.mpr hm : (m:ℂ) ≠ 0),s]
        exact Continuous.div continuous_const (by fun_prop) (fun _ => Complex.exp_ne_zero _)
    exact (hk.norm.mul_const ‖major J.D.q m‖).mono'
      (hk.aestronglyMeasurable.mul hc.aestronglyMeasurable)
      (Eventually.of_forall fun t => (packet_norm J u m t).le)
  have hu' : Summable (major J.D.q) :=
    (Z.principal J.D.q J.D.positive (s 0) (by rw [s_re];norm_num)).summable
  have hs : Summable (fun m => ∫ t : ℝ, ‖packet J u m t‖) := by
    simp_rw [packet_norm,integral_mul_const]
    exact hu'.norm.mul_left _
  have H := hasSum_integral_of_summable_integral_norm hi hs
  simp_rw [(packet_sum J Z u _).tsum_eq,packet_integral] at H
  simpa only [verticalSum,verticalAt,line,Complex.ofReal_ofNat,s] using H

theorem real_sum (Z : Zeta) {u : ℕ} (hu : 0 < u) :
    HasSum (term J u) (verticalSum J Z u 2).re := by
  simpa only [Complex.reCLM_apply,Complex.ofReal_re,Function.comp_def] using
    Complex.reCLM.hasSum (sum_vertical J Z hu)

theorem strip_ok {m : ℕ} (hm : 0 < m) (hK : 4*(m:ℝ) ≤ K J) (x : ℝ)
    (hx : x ∈ Set.Icc (-(m:ℝ)) 2) : 0 < ell J + x := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [twice_ell] at hK
  linarith [hx.1]

theorem growth (Z : Zeta) {u m : ℕ} (hu : 0 < u) (hm : 0 < m)
    (hK : 4*(m:ℝ) ≤ K J) : polygrowth (numerator J Z u) (-(m:ℝ)) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  obtain ⟨C,j,hC,hg⟩ := Z.growth (-(m:ℝ)) (by linarith)
  have hc : ContinuousOn (MellinBounds.envelope J u) (Set.Icc (-(m:ℝ)) 2) :=
    fun x hx => (envelope_cont J hu (strip_ok J hm hK x hx)).continuousWithinAt
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith : -(m:ℝ) ≤ 2)) hc
  refine ⟨|MellinBounds.envelope J u x| * J.D.q^m * C,j,by positivity,?_⟩
  intro z hz
  have hf := (factor_norm J hu z (strip_ok J hm hK _ hz)).trans
    ((hx hz).trans (le_abs_self _))
  have hr := removed_bound J hm z hz.1
  rw [numerator,norm_mul,norm_mul,mul_assoc (|_| * _)]
  exact mul_le_mul (mul_le_mul hf hr (norm_nonneg _) (abs_nonneg _)) (hg z hz)
    (norm_nonneg _) (by positivity)

theorem shift_sum (Z : Zeta) (H : Shift) {u m : ℕ} (hu : 0 < u) (hm : 0 < m)
    (hK : 4*(m:ℝ) ≤ K J) :
    verticalSum J Z u 2 - verticalSum J Z u (-(m:ℝ)) =
      ((cq J.D * (Cq J - Real.log u) : ℝ):ℂ) := by
  rw [← residue J Z hu]
  apply H _ _ (by simp [hm]) _ (growth J Z hu hm hK)
  intro z hz
  exact ((factor_diff J hu z (strip_ok J hm hK _ hz)).mul
    (removed_diff J.D.q z)).mul (Z.entire z)


def fee (m j : ℕ) (t : ℝ) := damping t + polynomialMajorant (-(m:ℝ)) j t

theorem fee_integrable (m j : ℕ) : Integrable (fee m j) :=
  damping_integrable.add (polynomial_integrable _ _)

theorem cost_bound (Z : Zeta) {u m j : ℕ} (hu : 0 < u) (hm : 0 < m)
    (hK : 4*(m:ℝ) ≤ K J) {C : ℝ} (hC : 0 ≤ C)
    (hz : ∀ z : ℂ, z.re ∈ Set.Icc (-(m:ℝ)) 2 → ‖Z.Z z‖ ≤ C*(1+‖z‖^j))
    (t : ℝ) :
    ‖g (line (-(m:ℝ)) t) * (numerator J Z u (line (-(m:ℝ)) t) /
      line (-(m:ℝ)) t)‖ ≤
      ((cost (-(m:ℝ)) * MellinBounds.envelope J u (-(m:ℝ))) * J.D.q^m * C) * fee m j t := by
  let a := -(m:ℝ)
  let z := line a t
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have ha : a < 0 := by unfold a; linarith
  have he : z.re = a := line_re _ _
  have hz' : z.re ∈ Set.Icc a 2 := by rw [he]; exact ⟨le_rfl,by linarith⟩
  have h₁ : 1 ≤ ‖z‖ := le_trans (show 1 ≤ |z.re| by
    rw [he,abs_of_neg ha]; unfold a; linarith) (Complex.abs_re_le_norm _)
  have hp := strip_ok J hm hK a ⟨le_rfl, by linarith⟩
  have hb := product_bound J hu ha.ne hp t
  have hp' := polynomial_bound J hu ha.ne hp j t
  rw [norm_mul,norm_pow,norm_neg] at hp'
  have hs : ‖g z * factor J u z‖ * (1+‖z‖^j) ≤
      (cost a * MellinBounds.envelope J u a) * fee m j t := by
    rw [fee,mul_add,mul_add,mul_one,mul_comm _ (‖z‖^j)]
    exact add_le_add hb hp'
  change ‖g z * (numerator J Z u z / z)‖ ≤ _
  rw [← mul_div_assoc,norm_div]
  apply le_trans (div_le_self (norm_nonneg _) h₁)
  rw [numerator,← mul_assoc,← mul_assoc,norm_mul,norm_mul]
  have hr := removed_bound J hm z hz'.1
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hr (norm_nonneg _)) (hz z hz')
    (norm_nonneg _) (by positivity)).trans (by
      have hl := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (J.D.q:ℝ)^m*C)
      unfold a at *
      linarith only [hl])


def charge (m j : ℕ) (C : ℝ) :=
  cost (-(m:ℝ)) * (8*π)^m * C * (∫ t : ℝ, fee m j t)

theorem negative (Z : Zeta) {u m j : ℕ} (hu : 0 < u) (hm : 0 < m)
    (hK : 4*(m:ℝ) ≤ K J) {C : ℝ} (hC : 0 ≤ C)
    (hz : ∀ z : ℂ, z.re ∈ Set.Icc (-(m:ℝ)) 2 → ‖Z.Z z‖ ≤ C*(1+‖z‖^j)) :
    ‖verticalSum J Z u (-(m:ℝ))‖ ≤ charge m j C * ((u:ℝ)/K J)^m := by
  unfold verticalSum verticalAt
  have h := norm_integral_le_of_norm_le ((fee_integrable m j).const_mul _)
    (Eventually.of_forall (cost_bound J Z hu hm hK hC hz))
  rw [integral_const_mul] at h
  have hq : 0 < (J.D.q:ℝ) := by exact_mod_cast J.D.positive
  have hh := negative_envelope J hu (m := m) (by rw [twice_ell] at hK;linarith)
  have hcost : 0 ≤ cost (-(m:ℝ)) := by unfold cost; positivity
  have hfee : 0 ≤ ∫ t : ℝ, fee m j t := by
    apply integral_nonneg
    intro t
    unfold fee polynomialMajorant damping
    positivity
  apply h.trans
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hcost)
      (by positivity : 0 ≤ (J.D.q:ℝ)^m)) hC) hfee)
  have hd : (((u:ℝ)/(K J*J.D.q))^m * (J.D.q:ℝ)^m) = ((u:ℝ)/K J)^m := by
    rw [← mul_pow]
    congr 1
    rw [← div_div,div_mul_cancel₀ _ hq.ne']
  unfold charge
  rw [← hd]
  exact le_of_eq (by ring)

theorem power_decay {u m : ℕ} {η A : ℝ} (hη : 0 < η)
    (hm : A/η < m) (hu : (u:ℝ) ≤ K J ^ (1-η)) :
    ((u:ℝ) / K J)^m ≤ K J ^ (-A) := by
  have hk := weight_gt J
  have hk' : 0 < K J := zero_lt_one.trans hk
  apply le_trans (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hu hk'.le) m)
  have h₁ : K J ^ (1-η) / K J = K J ^ (-η) := by
    rw [Real.rpow_sub hk',Real.rpow_one,Real.rpow_neg hk'.le]
    field_simp
    ring
  rw [h₁,← Real.rpow_mul_natCast hk'.le]
  exact Real.rpow_le_rpow_of_exponent_le hk.le (by nlinarith [(div_lt_iff₀ hη).mp hm])

/-- No upper bound on the conductor is needed for this estimate. -/
theorem uniform {η A : ℝ} (hη : 0 < η) (hA : 0 < A) (H : Inputs) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → ∀ u : ℕ,
      0 < u → (u:ℝ) ≤ K J ^ (1-η) → Summable (term J u) ∧
      |(∑' m, term J u m) - cq J.D * (Cq J - Real.log u)| ≤ C * K J ^ (-A) := by
  obtain ⟨m,he⟩ := exists_nat_gt (A/η)
  have hp : (0:ℝ) < m := (div_pos hA hη).trans he
  have hm : 0 < m := by exact_mod_cast hp
  obtain ⟨Z⟩ := H.zeta
  obtain ⟨C,j,hC,hg⟩ := Z.growth (-(m:ℝ)) (by linarith)
  let D := 1 + |charge m j C|
  have hd : 0 < D := by unfold D; positivity
  refine ⟨D,4*m,hd,?_⟩
  intro J hK u hu hs
  have h := real_sum J Z hu
  refine ⟨h.summable,?_⟩
  have hv := shift_sum J Z H.shift hu hm hK
  have hr : (verticalSum J Z u 2).re - cq J.D * (Cq J - Real.log u) =
      (verticalSum J Z u (-(m:ℝ))).re := by
    have eq := congrArg Complex.re hv
    rw [Complex.sub_re,Complex.ofReal_re] at eq
    linarith
  rw [h.tsum_eq,hr]
  have hk := zero_lt_one.trans (weight_gt J)
  refine (Complex.abs_re_le_norm _).trans ((negative J Z hu hm hK hC hg).trans ?_)
  exact mul_le_mul (show charge m j C ≤ D by unfold D; linarith [le_abs_self (charge m j C)])
    (power_decay J hη he hs) (by positivity) hd.le

end QuadraticTwists.Arithmetic.DiagonalMellin
