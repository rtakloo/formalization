import QuadraticTwists.ZZPolynomialProfiles
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! Independent application tests for Proposition 21.2.
This file is external to the formal development. It retains the analytic
and arithmetic input data as parameters in all moment applications. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile.Edge
open Sieve TraceError Filter Topology Finset
open scoped ContDiff

theorem constant_excluded (a : ℝ) : ¬ Rank.Test a (fun _ => 1) := by
  rintro ⟨_, c, hc, hz⟩
  exact one_ne_zero (hz a hc.le)

theorem linear_excluded {a : ℝ} (ha : 0 < a) : ¬ Rank.Test a (fun x => x) := by
  rintro ⟨_, c, hc, hz⟩
  exact ha.ne' (hz a hc.le)

theorem midpoint_nondiff (a : ℝ) :
    ¬ DifferentiableAt ℝ (fun x => |x-a/2|) (a/2) := by
  intro hd
  have ht : DifferentiableAt ℝ (fun x : ℝ => x+a/2) 0 :=
    differentiableAt_id.add_const _
  have h : DifferentiableAt ℝ ((fun x => |x-a/2|) ∘ (fun x => x+a/2)) 0 :=
    DifferentiableAt.comp _ (by simpa using hd) ht
  exact not_differentiableAt_abs_zero (by simpa [Function.comp_def] using h)

/-- At a shift by exactly a, a unit atom at 0 contributes all of its
weight. The left coordinate is evaluated at a, including that point. -/
def origin : Atoms where
  ι := Unit
  u := fun _ => 0
  w := fun _ => 1

theorem atom_retained (a : ℝ) :
    origin.eval (fun x => closedProfile a (fun _ => 1) (a+x)) = 1 ∧
    origin.cdf 0 - origin.cdf (0-1) = 1 := by
  change (∑ _ : Unit, (1:ℝ) * closedProfile a (fun _ => 1) (a+0)) = 1 ∧
    (∑ _ : Unit, if (0:ℝ) ≤ 0 then (1:ℝ) else 0) -
    (∑ _ : Unit, if (0:ℝ) ≤ 0-1 then (1:ℝ) else 0) = 1
  norm_num [closedProfile]

/-- Both limits with no restrictions on the polynomial vectors beyond
the common parity index set, and with the local unit coefficient explicit. -/
def JointLimits (J : ℕ → Instance) (a : ℝ) (n : ℕ) (P S : Finset ℕ)
    (u r t : ℕ → ℝ) (g f : ℝ → ℝ) :=
    Tendsto (fun k => mean (J k).F (fun l =>
      (∑ s ∈ S, u s * eigen (J k).F l s) * polyY J P a (Rank.indices n) r g k l))
      atTop (𝓝 ((if 1 ∈ S then u 1 else 0) * polyM a (Rank.indices n) r g)) ∧
    Tendsto (fun k => mean (J k).F (fun l =>
      (∑ s ∈ S, u s * eigen (J k).F l s) * (polyY J P a (Rank.indices n) r g k l *
        polyY J P a (Rank.indices n) t f k l)))
      atTop (𝓝 ((if 1 ∈ S then u 1 else 0) *
        (polyM a (Rank.indices n) r g * polyM a (Rank.indices n) t f +
        Rank.inner a (polyE a (Rank.indices n) r g) (polyE a (Rank.indices n) t f))))

variable (J : ℕ → Instance) (E : PrimeEstimates) (Hs : RankReduction.SplitInputs)
    (Hi : Arithmetic.StationaryPhase.Rank.Inputs) {δ m : ℝ} (hd : 0 ≤ δ) (hm : 0 < m)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ m*K (J k)^δ)
    (rule : Residue.Leibniz) {a : ℝ} (ha : 0 < a) (ha' : a < Residue.length δ)
include E Hs Hi hd hm hw hq rule ha ha'

section
variable (n : ℕ) (hsgn : ∀ᶠ k in atTop, sign (J k).F (J k).D = (-1:ℂ)^n)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (S : Finset ℕ) (u : ℕ → ℝ) (hs : ∀ s ∈ S, LocalIndex P s) (r t : ℕ → ℝ)
include hsgn hp hs

theorem constant_linear : JointLimits J a n P S u r t (fun _ => 1) (fun x => x) :=
  polynomial_moments_smooth J E Hs Hi hd hm hw hq rule n hsgn P hp ha ha' S u hs r t
    (g := fun _ => 1) (f := fun x => x) contDiffOn_const contDiffOn_id

theorem midpoint_kink : JointLimits J a n P S u r t (fun x => |x-a/2|) (fun x => x) :=
  polynomial_moments_continuous J E Hs Hi hd hm hw hq rule n hsgn P hp ha ha' S u hs r t
    (g := fun x => |x-a/2|) (f := fun x => x)
    (continuous_id.sub continuous_const).abs.continuousOn continuousOn_id

/-- The value to the right of a can be changed discontinuously. -/
theorem right_jump :
    JointLimits J a n P S u r t (closedProfile a (fun _ => 1)) (fun x => x) := by
  have h : ContDiffOn ℝ ∞ (closedProfile a (fun _ => 1)) (Set.Icc 0 a) :=
    (contDiffOn_const (c := (1:ℝ))).congr fun x hx => if_pos hx.2
  exact polynomial_moments_smooth J E Hs Hi hd hm hw hq rule n hsgn P hp ha ha' S u hs r t
    h contDiffOn_id

end

/-- Degree 0, no local restriction. Evaluate both limits exactly.
The first moment is a. For 1 against x the product of means is
a^3/2 and the inner product is a^2/2. -/
theorem zero_order (hsgn : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1) :
    Tendsto (fun k => mean (J k).F (Y J ∅ a 0 (fun _ => 1) k)) atTop (𝓝 a) ∧
    Tendsto (fun k => mean (J k).F (fun l => Y J ∅ a 0 (fun _ => 1) k l *
        Y J ∅ a 0 (fun x => x) k l)) atTop (𝓝 ((a+1)*a^2/2)) := by
  have hs : ∀ s ∈ ({1} : Finset ℕ), LocalIndex ∅ s := by
    intro s h
    obtain rfl := Finset.mem_singleton.mp h
    exact ⟨one_pos, fun _ hp hdvd => (hp.not_dvd_one hdvd).elim⟩
  have h := polynomial_moments_smooth J E Hs Hi hd hm hw hq rule 0
    (by simpa using hsgn) ∅ (by simp) ha ha' {1} (fun _ => 1) hs
    (fun _ => 1) (fun _ => 1) (g := fun _ => 1) (f := fun x => x)
    contDiffOn_const contDiffOn_id
  have hidx : Rank.indices 0 = {0} := by decide
  simp [hidx, eigen_one, polyY, polyM, Rank.J, Rank.inner, polyE, Rank.Form,
    intervalIntegral.integral_const, integral_id] at h
  rw [show (a+1)*a^2/2 = a*(a^2/2)+a^2/2 by ring]
  exact h

#print axioms constant_excluded
#print axioms linear_excluded
#print axioms midpoint_nondiff
#print axioms atom_retained
#print axioms constant_linear
#print axioms midpoint_kink
#print axioms right_jump
#print axioms zero_order
end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile.Edge
