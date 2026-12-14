import QuadraticTwists.Arithmetic
import QuadraticTwists.Moments
import QuadraticTwists.LargeValues
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # Conditional applications to central values and derivatives
The events use the continued twists themselves. Moment estimates,
including control of failure sets, remain hypotheses.
-/

noncomputable section
open Filter Finset Topology
namespace QuadraticTwists.Arithmetic

structure Instance where
  F : Population
  D : Twist
  X : Continued F D

namespace Instance

/-- The completion in §21, in a coordinate centered at zero. -/
def completed (J : Instance) (i : Fin J.F.d) (s : ℂ) : ℂ :=
  ((J.D.q : ℂ) / (2 * Real.pi)) ^ s *
    Complex.Gamma ((J.F.halfWeight : ℂ) + s) / Complex.Gamma J.F.halfWeight *
      J.X.L i ((J.F.halfWeight : ℂ) + s)

theorem completed_zero (J : Instance) (i : Fin J.F.d) :
    J.completed i 0 = J.X.central i := by
  have h : Complex.Gamma (J.F.halfWeight : ℂ) ≠ 0 := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero J.F.weight_pos.ne'
    rw [hm,Nat.cast_succ,Complex.Gamma_nat_eq_factorial]
    exact_mod_cast Nat.factorial_ne_zero m
  simp [completed,Continued.central,h]

/-- The central strip suffices here. At poles of Gamma, a pointwise
product with the totalized Gamma function need not give the analytic
continuation. Both Gamma arguments have positive real part in this strip. -/
def FE (J : Instance) : Prop :=
  ∀ i (s : ℂ), |s.re| < (J.F.halfWeight : ℝ) →
    J.completed i s = sign J.F J.D * J.completed i (-s)

theorem strip_of_completion (J : Instance) (Λ : Fin J.F.d → ℂ → ℂ)
    (right : ∀ i (s : ℂ), 0 < (J.F.halfWeight:ℝ) + s.re → Λ i s = J.completed i s)
    (symm : ∀ i s, Λ i s = sign J.F J.D * Λ i (-s)) : J.FE := by
  intro i s hs
  obtain ⟨hl,hu⟩ := abs_lt.mp hs
  rw [← right i s (by linarith),← right i (-s) (by rw [Complex.neg_re]; linarith)]
  exact symm i s

theorem vanishes (J : Instance) (fe : J.FE) (neg : sign J.F J.D = -1)
    (i : Fin J.F.d) : J.X.central i = 0 := by
  apply J.X.forced_zero neg _ i
  intro j
  simpa only [neg_zero,J.completed_zero] using fe j 0 (by simpa using J.F.weight_pos)

def SimpleZero (J : Instance) (i : Fin J.F.d) : Prop :=
  J.X.central i = 0 ∧ deriv (J.X.L i) (J.F.halfWeight : ℂ) ≠ 0

/-- The scale b_h in the article. -/
def scale (J : Instance) (h : ℝ) : ℝ :=
  let L := Real.log (2 * (J.F.halfWeight : ℝ))
  L ^ (-(1/2) : ℝ) * Real.exp (-h * Real.sqrt (Real.log L))

variable (J : ℕ → Instance) (μ : ∀ k, Law (J k).F.d)

def family : Moments.Family where
  size k := (J k).F.d
  w k := (μ k).w
  nonneg k := (μ k).nonneg

theorem total_one (k : ℕ) : (family J μ).total k = 1 := by
  simpa [Moments.Family.total, Moments.Family.mean,family] using (μ k).total

def centralEvent (h : ℕ → ℝ) : (family J μ).Event :=
  fun k => {i | (J k).scale (h k) ≤ ‖(J k).X.central i‖}

def derivativeEvent (b : ℕ → ℝ) : (family J μ).Event :=
  fun k => {i | b k ≤ ‖deriv ((J k).X.L i) ((J k).F.halfWeight : ℂ)‖}

def simpleEvent : (family J μ).Event := fun k => {i | (J k).SimpleZero i}

/-- Apply the profile bounds to the actual central-value event. In the
paper h tends to infinity and the data have positive root number.
Those restrictions belong to the construction of the profiles. -/
theorem central_lower (h : ℕ → ℝ) {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2)
    (hm : (family J μ).Profile (centralEvent J μ h) 1 1 (1+δ) ((1-2*δ)/3)) :
    (1-2*δ)/(4+δ) ≤ liminf ((family J μ).mass (centralEvent J μ h)) atTop := by
  have hh := (family J μ).single_twist (centralEvent J μ h) hd hd' hm
  rw [one_mul] at hh
  exact (family J μ).liminf_of_lower _ hh
    (Eventually.of_forall fun k => (total_one J μ k).le)

/-- A large first derivative forces a simple zero on negative-sign rows.
This proves the conditional 37/64 claim from §21 for positive thresholds
with the indicated moment and optimization inputs. -/
theorem simple_lower (b : ℕ → ℝ) (hb : ∀ᶠ k in atTop, 0 < b k)
    (hfe : ∀ k, (J k).FE) (hneg : ∀ k, sign (J k).F (J k).D = -1)
    (hm : (family J μ).RankProfiles (derivativeEvent J μ b)
      (1/3) (fun a => (1+a)^3 - 1)) :
    37/64 ≤ liminf ((family J μ).mass (simpleEvent J μ)) atTop := by
  refine (family J μ).liminf_of_lower (simpleEvent J μ) ?_
    (Eventually.of_forall fun k => (total_one J μ k).le)
  intro p hp
  filter_upwards [(family J μ).simple_zero_constant (derivativeEvent J μ b) hm p hp, hb]
    with k hk hbk
  refine hk.trans_le ?_
  unfold Moments.Family.mass Moments.Family.mean
  apply sum_le_sum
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

end Instance
end QuadraticTwists.Arithmetic
