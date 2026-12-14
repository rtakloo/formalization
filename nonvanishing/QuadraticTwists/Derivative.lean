import QuadraticTwists.Applications
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The first-derivative optimization in §21.2
For R(y) = y the moment functional and excess second moment reduce to
∫ (1+x)g(x) dx and ∫ g(x)^2/3 dx. We construct smooth profiles with
support bounded away from the right endpoint and prove the lower fraction
directly. The moment asymptotics and failure-set estimate are inputs.
-/
noncomputable section
open Filter Topology MeasureTheory Real
namespace QuadraticTwists.Derivative
open Moments
open scoped ContDiff

def first (a : ℝ) (g : ℝ → ℝ) := ∫ x in (0:ℝ)..a, (1+x)*g x
def excess (a : ℝ) (g : ℝ → ℝ) := ∫ x in (0:ℝ)..a, (g x)^2/3

def profile (a b x : ℝ) := 3*(1+x)*smoothTransition ((a+b-2*x)/(a-b))

theorem smooth (a b : ℝ) : ContDiff ℝ ∞ (profile a b) := by
  unfold profile
  exact (contDiff_const.mul (contDiff_const.add contDiff_id) : ContDiff ℝ ∞ (fun x : ℝ => 3*(1+x))).mul
    (smoothTransition.contDiff.comp (g := smoothTransition)
      (f := fun x => (a+b-2*x)/(a-b))
      ((contDiff_const.sub (contDiff_const.mul contDiff_id)).div_const _))

theorem right {a b x : ℝ} (h : b < a) (hx : (a+b)/2 ≤ x) : profile a b x = 0 := by
  have hz : (a+b-2*x)/(a-b) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [profile,smoothTransition.zero_of_nonpos hz,mul_zero]

theorem left {a b x : ℝ} (h : b < a) (hx : x ≤ b) : profile a b x = 3*(1+x) := by
  have ho : 1 ≤ (a+b-2*x)/(a-b) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  rw [profile,smoothTransition.one_of_one_le ho,mul_one]

theorem cubic (b : ℝ) :
    (∫ x in (0:ℝ)..b, (1+x)*(3*(1+x))) = (1+b)^3-1 := by
  have hd (x : ℝ) (_ : x ∈ Set.uIcc 0 b) :
      HasDerivAt (fun t => (1+t)^3) ((1+x)*(3*(1+x))) x := by
    convert (((hasDerivAt_id' x).const_add 1).pow 3) using 1
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun x : ℝ => (1+x)*(3*(1+x)))).intervalIntegrable _ _)]
  norm_num

theorem estimates {a b : ℝ} (hb : 0 < b) (h : b < a) :
    (1+b)^3-1 ≤ first a (profile a b) ∧ 0 ≤ excess a (profile a b) ∧
    excess a (profile a b) ≤ first a (profile a b) := by
  have ha := hb.trans h
  have hc := (smooth a b).continuous
  have hi : Continuous (fun x => (1+x)*profile a b x) := by fun_prop
  have he : Continuous (fun x => (profile a b x)^2/3) := by fun_prop
  have hn (x : ℝ) : 0 ≤ (1+x)*profile a b x := by
    unfold profile
    rw [show ∀ t : ℝ, (1+x)*(3*(1+x)*t) = 3*(1+x)^2*t by intro t; ring]
    exact mul_nonneg (by positivity) (smoothTransition.nonneg _)
  unfold first excess
  refine ⟨?_,intervalIntegral.integral_nonneg_of_forall ha.le (fun x => by positivity),?_⟩
  · rw [← cubic, ← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable 0 b) (hi.intervalIntegrable b a)]
    have hh : (∫ x in (0:ℝ)..b, (1+x)*(3*(1+x))) =
        ∫ x in (0:ℝ)..b, (1+x)*profile a b x := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hb.le]
      intro x hx
      simp only [left h hx.2]
    rw [hh]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall h.le hn)
  · apply intervalIntegral.integral_mono_on ha.le (he.intervalIntegrable _ _) (hi.intervalIntegrable _ _)
    intro x hx
    have hp : 0 ≤ profile a b x :=
      mul_nonneg (by linarith [hx.1]) (smoothTransition.nonneg _)
    have hl : profile a b x ≤ 3*(1+x) :=
      mul_le_of_le_one_right (by linarith [hx.1]) (smoothTransition.le_one _)
    nlinarith only [mul_le_mul_of_nonneg_right hl hp]


variable {F : Family} {E : F.Event} {A : ℝ}

/-- The n=1 moments of Proposition 21.2 after normalization, with the
negligible contribution on the complement of the event, for fixed profiles. -/
def Inputs (F : Family) (E : F.Event) (A : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → a < A → ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g →
    (∃ c : ℝ, c < a ∧ ∀ x, c ≤ x → g x = 0) →
    F.Bounds E (first a g) ((first a g)^2 + excess a g)

theorem optimize (hA : 0 < A) (h : Inputs F E A) :
    Lower (F.mass E) (1 - 1/(1+A)^3) := by
  have hh : Tendsto (fun b : ℝ => 1 - 1/(1+b)^3) (𝓝[<] A) (𝓝 (1 - 1/(1+A)^3)) := by
    have hi : Tendsto (fun b : ℝ => b) (𝓝[<] A) (𝓝 A) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact tendsto_const_nhds.sub (tendsto_const_nhds.div ((hi.const_add 1).pow 3) (by positivity))
  apply lower_of_limit hh
  filter_upwards [Ioo_mem_nhdsLT hA] with b hb
  obtain ⟨hb0,hbA⟩ := hb
  let a := (A+b)/2
  have hba : b < a := by unfold a; linarith
  have hdata := h a (hb0.trans hba) (by unfold a; linarith) (profile a b)
    (smooth a b) ⟨(a+b)/2,by linarith,fun _ => right hba⟩
  obtain ⟨hm,he,hem⟩ := estimates hb0 hba
  let m := first a (profile a b)
  let e := excess a (profile a b)
  have hm0 : 0 < m := by
    apply lt_of_lt_of_le _ hm
    nlinarith only [hb0,sq_nonneg b,pow_nonneg hb0.le 3]
  have hs : 0 < m^2 + e := add_pos_of_pos_of_nonneg (by positivity) he
  have hq : 1 - 1/(1+b)^3 ≤ m^2/(m^2+e) := by
    calc
      _ = ((1+b)^3-1)/(1+b)^3 := by rw [sub_div,div_self (by positivity)]
      _ ≤ m/(1+m) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        change (1+b)^3-1 ≤ m at hm
        linarith only [hm]
      _ ≤ m^2/(m^2+e) := by
        rw [div_le_div_iff₀ (by positivity) hs]
        change e ≤ m at hem
        linarith only [mul_le_mul_of_nonneg_left hem hm0.le]
  exact fun p hp => F.from_positive_second E hdata hs p (hp.trans_le hq)

theorem proportion {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2)
    (h : Inputs F E ((1-2*δ)/(3+3*δ))) :
    Lower (F.mass E) (1 - ((3+3*δ)/(4+δ))^3) := by
  have he := optimize (by exact div_pos (by linarith) (by linarith)) h
  rw [show 1+(1-2*δ)/(3+3*δ) = (4+δ)/(3+3*δ) by field_simp; ring,
    one_div,← inv_pow,inv_div] at he
  exact he

end QuadraticTwists.Derivative

namespace QuadraticTwists.Derivative

/-- Reduction of Jg(0) + J²g(0) by integration by parts. -/
theorem first_eq (a : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    first a g = (∫ x in (0:ℝ)..a, g x) + ∫ x in (0:ℝ)..a, ∫ t in x..a, g t := by
  let J := fun x : ℝ => ∫ t in x..a, g t
  have hd (x : ℝ) : HasDerivAt J (-g x) x :=
    intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable _ _)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hc : Continuous J := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have ht : Continuous (fun x => (1+x)*g x) := by fun_prop
  have hh (x : ℝ) (_ : x ∈ Set.uIcc 0 a) :
      HasDerivAt (fun t => (1+t)*J t) (J x - (1+x)*g x) x := by
    convert ((hasDerivAt_id' x).const_add 1).mul (hd x) using 1
    ring
  have hp := intervalIntegral.integral_eq_sub_of_hasDerivAt hh
    ((hc.sub ht).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable 0 a) (ht.intervalIntegrable 0 a),
    show J a = 0 by simp [J]] at hp
  change first a g = J 0 + ∫ x in (0:ℝ)..a, J x
  unfold first
  linarith only [hp]

theorem excess_eq (a : ℝ) (g : ℝ → ℝ) :
    excess a g = ∫ x in (0:ℝ)..a, ∫ y in (0:ℝ)..1, (g x*y)^2 := by
  apply intervalIntegral.integral_congr
  intro x _
  simp only [mul_pow,intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  ring

end QuadraticTwists.Derivative

namespace QuadraticTwists.Arithmetic.Instance
open Moments

/-- The completion factor equals one at the center. Its derivative
drops out because the center is a zero. -/
theorem completed_deriv (J : Instance) (i : Fin J.F.d) (hz : J.X.central i = 0) :
    deriv (J.completed i) 0 = deriv (J.X.L i) (J.F.halfWeight : ℂ) := by
  let l := (J.F.halfWeight : ℂ)
  let c := (J.D.q : ℂ)/(2*Real.pi)
  have hl : 0 < l.re := by simpa [l] using J.F.weight_pos
  have hc : c ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr J.D.positive.ne')
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hg : Complex.Gamma l ≠ 0 := by
    unfold l
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero J.F.weight_pos.ne'
    rw [hm,Nat.cast_succ,Complex.Gamma_nat_eq_factorial]
    exact_mod_cast Nat.factorial_ne_zero m
  have hgd := Complex.differentiableAt_Gamma (l + 0) (by
    intro m hm
    have e := congrArg Complex.re hm
    simp only [add_zero,Complex.neg_re,Complex.natCast_re] at e
    linarith [Nat.cast_nonneg (α := ℝ) m])
  have hld := ((J.X.entire i) (l+0) (Set.mem_univ _)).differentiableAt
  have hid := (hasDerivAt_id' (0 : ℂ)).const_add l
  have hd := ((((hasDerivAt_id' (0 : ℂ)).const_cpow (Or.inl hc)).mul
    (hgd.hasDerivAt.comp 0 hid)).div_const (Complex.Gamma l)).mul
      (hld.hasDerivAt.comp 0 hid)
  change J.X.L i l = 0 at hz
  exact hd.deriv.trans (by simp [hz,hg]; rfl)

/-- Direct route from fixed smooth profile estimates for n=1 to the
simple-zero proportion, without an optimization hypothesis. -/
theorem simple_lower_smooth (J : ℕ → Instance) (μ : ∀ k, Law (J k).F.d)
    (b : ℕ → ℝ) (hb : ∀ᶠ k in atTop, 0 < b k)
    (hfe : ∀ k, (J k).FE) (hneg : ∀ k, sign (J k).F (J k).D = -1)
    (hm : Derivative.Inputs (family J μ) (derivativeEvent J μ b) (1/3)) :
    37/64 ≤ liminf ((family J μ).mass (simpleEvent J μ)) atTop := by
  have hh : Lower ((family J μ).mass (derivativeEvent J μ b)) (37/64) := by
    have hd := Derivative.optimize (by norm_num : (0:ℝ) < 1/3) hm
    norm_num at hd ⊢
    exact hd
  refine (family J μ).liminf_of_lower (simpleEvent J μ) ?_
    (Eventually.of_forall fun k => (total_one J μ k).le)
  intro p hp
  filter_upwards [hh p hp, hb] with k hk hbk
  refine hk.trans_le ?_
  unfold Moments.Family.mass Moments.Family.mean
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ ((family J μ).nonneg k i)
  dsimp only
  by_cases hi : i ∈ derivativeEvent J μ b k
  · have hd : b k ≤ ‖deriv ((J k).X.L i) ((J k).F.halfWeight : ℂ)‖ := hi
    have hs : i ∈ simpleEvent J μ k :=
      ⟨(J k).vanishes (hfe k) (hneg k) i, norm_pos_iff.mp (hbk.trans_le hd)⟩
    rw [if_pos hi,if_pos hs]
  · rw [if_neg hi]
    split <;> norm_num

end QuadraticTwists.Arithmetic.Instance

namespace QuadraticTwists.Derivative

/-- No smooth first-derivative profile can improve the squared ratio
in §21.2 at a given length, even without the cutoff requirement. -/
theorem sharp {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hg : Continuous g) :
    (first a g)^2 ≤ ((1+a)^3-1)*excess a g := by
  let S := (1+a)^3-1
  let m := first a g
  have hs : 0 < S := by
    unfold S
    nlinarith only [ha,sq_nonneg a,pow_nonneg ha.le 3]
  have hf : Continuous (fun x => (1+x)*g x) := by fun_prop
  have he : Continuous (fun x => (g x)^2/3) := by fun_prop
  have hp : Continuous (fun x : ℝ => (1+x)*(3*(1+x))) := by fun_prop
  have hn : 0 ≤ ∫ x in (0:ℝ)..a,
      S^2*((g x)^2/3) - (2*S*m)*((1+x)*g x) + m^2*((1+x)*(3*(1+x))) := by
    apply intervalIntegral.integral_nonneg_of_forall ha.le
    intro x
    calc
      0 ≤ (S*g x - 3*m*(1+x))^2/3 := by positivity
      _ = _ := by ring
  have h₁ := (continuous_const.mul he : Continuous (fun x => S^2*((g x)^2/3))).intervalIntegrable (μ := volume) 0 a
  have h₂ := (continuous_const.mul hf : Continuous (fun x => 2*S*m*((1+x)*g x))).intervalIntegrable (μ := volume) 0 a
  have h₃ := (continuous_const.mul hp : Continuous (fun x => m^2*((1+x)*(3*(1+x))))).intervalIntegrable (μ := volume) 0 a
  rw [intervalIntegral.integral_add (h₁.sub h₂) h₃, intervalIntegral.integral_sub h₁ h₂,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,cubic] at hn
  change 0 ≤ S^2*excess a g - (2*S*m)*m + m^2*S at hn
  change m^2 ≤ S*excess a g
  apply le_of_mul_le_mul_left _ hs
  apply sub_nonneg.mp
  convert hn using 1
  ring

end QuadraticTwists.Derivative
