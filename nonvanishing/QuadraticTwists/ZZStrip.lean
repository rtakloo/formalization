import QuadraticTwists.ZZBase
import QuadraticTwists.ZZApprox

/-! # Right endpoint and uniformity under translation

The arithmetic samples include the value at the endpoint. We cut off only
strictly above a. The CDF estimate controls every translated interval of
width d, even when it contains the atom at the origin.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve Filter Topology Finset Real Squarefree HarmonicBox
open scoped Classical ContDiff

def closedProfile (a : ℝ) (g : ℝ → ℝ) (x : ℝ) := if x ≤ a then g x else 0

theorem closedProfile_past (a : ℝ) (g : ℝ → ℝ) : ∀ x, a < x → closedProfile a g x = 0 :=
  fun _ hx => if_neg (not_le.mpr hx)

theorem closedProfile_eq (I : Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ) :
    Typical.profileOf (boxAt I P a) (extension a g) =
    Typical.profileOf (boxAt I P a) (extension a (closedProfile a g)) := by
  funext c
  rw [Typical.profileOf, Typical.profileOf, argument I P g ha (ix_one _ _),
    argument I P _ ha (ix_one _ _)]
  by_cases hx : index (boxAt I P a).p c ≤ (boxAt I P a).X
  · have h : log (index (boxAt I P a).p c) / T I ≤ a := by
      rw [div_le_iff₀ (T_positive I), ← log_boxAt I P a]
      exact Real.log_le_log (index_pos _ _) hx
    rw [closedProfile,if_pos h]
  · simp only [Squarefree.cut,if_neg hx,zero_mul]

theorem single_closed (I : Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ)
    (n : ℕ) : singleMoment (boxAt I P a) (extension a g) n =
      singleMoment (boxAt I P a) (extension a (closedProfile a g)) n := by
  simp only [singleMoment, firstWeight, closedProfile_eq I P ha g]

theorem mixed_closed (I : Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a) (g f : ℝ → ℝ)
    (m n : ℕ) : pairFunctional (boxAt I P a) (extension a g) (extension a f)
        (DiffTrace.power m n) =
      pairFunctional (boxAt I P a) (extension a (closedProfile a g))
        (extension a (closedProfile a f)) (DiffTrace.power m n) := by
  simp only [pairFunctional,LinearMap.coe_mk,AddHom.coe_mk,
    closedProfile_eq I P ha g,closedProfile_eq I P ha f]

variable {A : Atoms} {a d C D : ℝ} {g h f r : ℝ → ℝ}

theorem cdf_strip (hA : A.On a) (hd : 0 ≤ d)
    (hdisc : ∀ t ∈ Set.Icc 0 a, |A.cdf t - t| ≤ d) {t : ℝ} (ht : t ≤ a) :
    A.cdf t - A.cdf (t-d) ≤ 3*d := by
  have hp (y : ℝ) : 0 ≤ A.cdf y := by
    apply sum_nonneg
    intro i _
    split
    · exact (hA i).1
    · exact le_rfl
  by_cases ht' : 0 ≤ t
  · have hu := (abs_le.mp (hdisc t ⟨ht',ht⟩)).2
    by_cases hl : 0 ≤ t-d
    · linarith [(abs_le.mp (hdisc (t-d) ⟨hl,by linarith⟩)).1]
    · linarith [hp (t-d)]
  · have hz : A.cdf t = 0 := by
      apply sum_eq_zero
      intro i _
      split
      next hi => by_contra hw; exact ht' (((hA i).2 hw).1.trans hi)
      next => rfl
    linarith [hp (t-d)]

/-- A pair of profiles, bounded everywhere on the interval, with small
error except possibly near its right endpoint. -/
def StripClose (a d C : ℝ) (g h : ℝ → ℝ) : Prop :=
  0 ≤ C ∧ ∀ x ∈ Set.Icc 0 a, |g x| ≤ C ∧ |h x| ≤ C ∧ (x ≤ a-d → |g x - h x| ≤ d)

theorem closed_bound (hC : 0 ≤ C) (hg : ∀ x ∈ Set.Icc 0 a, |g x| ≤ C)
    {x : ℝ} (hx : 0 ≤ x) : |closedProfile a g x| ≤ C := by
  unfold closedProfile
  split
  next h => exact hg _ ⟨hx,h⟩
  next => simpa using hC

theorem strip_eval (hA : A.On a) (hd : 0 ≤ d) (hm : ∑ i, A.w i ≤ a+1)
    (hdisc : ∀ t ∈ Set.Icc 0 a, |A.cdf t - t| ≤ d)
    (hc : StripClose a d C g h) (u : ℝ) (hu : 0 ≤ u) :
    A.eval (fun x => |closedProfile a g (u+x) - closedProfile a h (u+x)|) ≤
      (a+1+6*C)*d := by
  let t := a-u
  have hC := hc.1
  have hstrip := cdf_strip hA hd hdisc (show t ≤ a by unfold t; linarith)
  have hs := mul_le_mul_of_nonneg_right hstrip (show 0 ≤ 2*C by positivity)
  refine le_trans (b := (∑ i, A.w i)*d + (A.cdf t - A.cdf (t-d))*(2*C)) ?_
    (by nlinarith [mul_le_mul_of_nonneg_right hm hd])
  simp only [Atoms.eval,Atoms.cdf,← sum_sub_distrib,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hw : A.w i = 0
  · simp [hw]
  have hw' := (hA i).1
  have hx := add_nonneg hu ((hA i).2 hw).1
  by_cases ht : A.u i ≤ t
  · have hx' : u + A.u i ≤ a := by unfold t at ht; linarith
    obtain ⟨h₁,h₂,h₃⟩ := hc.2 _ ⟨hx,hx'⟩
    simp only [closedProfile,if_pos hx',if_pos ht]
    by_cases hl : A.u i ≤ t-d
    · rw [if_pos hl,sub_self,zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_left (h₃ (by unfold t at hl; linarith)) hw'
    · rw [if_neg hl,sub_zero]
      apply le_trans _ (le_add_of_nonneg_left (mul_nonneg hw' hd))
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) hw'
  · have hx' : ¬ u + A.u i ≤ a := by unfold t at ht; linarith
    simp only [closedProfile,if_neg hx',if_neg ht,if_neg (show ¬ A.u i ≤ t-d by linarith),
      sub_self,abs_zero,mul_zero,zero_mul,add_zero]
    exact mul_nonneg hw' hd

theorem strip_pair_eval (hA : A.On a) (hd : 0 ≤ d) (hm : ∑ i, A.w i ≤ a+1)
    (hdisc : ∀ t ∈ Set.Icc 0 a, |A.cdf t - t| ≤ d)
    (hc : StripClose a d C g h) (hr : StripClose a d D f r)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    A.eval (fun x => |closedProfile a g (u+x)*closedProfile a f (v+x) -
        closedProfile a h (u+x)*closedProfile a r (v+x)|) ≤
      ((a+1+6*C)*D + (a+1+6*D)*C)*d := by
  rw [add_mul,mul_right_comm _ D d,mul_right_comm _ C d]
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_right (strip_eval hA hd hm hdisc hc u hu) hr.1)
    (mul_le_mul_of_nonneg_right (strip_eval hA hd hm hdisc hr v hv) hc.1))
  simp only [Atoms.eval,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hw : A.w i = 0
  · simp [hw]
  have hi := ((hA i).2 hw).1
  have hf := closed_bound hr.1 (fun x hx => (hr.2 x hx).1) (add_nonneg hv hi)
  have hh := closed_bound hc.1 (fun x hx => (hc.2 x hx).2.1) (add_nonneg hu hi)
  rw [mul_assoc,mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hA i).1
  have alg (b c e k : ℝ) : b*c - e*k = (b-e)*c + (c-k)*e := by ring
  rw [alg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hf (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hh (abs_nonneg _))

/-- The coefficient limit follows by choosing the smooth approximation
first and passing to the arithmetic limit second. No rate in the
approximation index is needed for that second limit. -/
theorem strip_transfer {b : ℝ} {F : ℕ → ℝ} {H : ℕ → ℕ → ℝ} {c : ℕ → ℝ}
    (lim : ∀ l, Tendsto (H l) atTop (𝓝 (c l))) (hc : Tendsto c atTop (𝓝 b))
    (L : ℝ) (h : ∀ l, ∀ᶠ k in atTop, |F k - H l k| ≤ L * taperWidth l) :
    Tendsto F atTop (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun l => L*taperWidth l) atTop (𝓝 0) := by
    simpa using taperWidth_top.const_mul L
  obtain ⟨l,hl,hl'⟩ := ((ht.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))).and
    (Metric.tendsto_nhds.mp hc (ε/3) (by positivity))).exists
  filter_upwards [h l,Metric.tendsto_nhds.mp (lim l) (ε/3) (by positivity)] with k hk hk'
  have hl₁ : L * taperWidth l < ε/3 := hl
  rw [← Real.dist_eq] at hk
  linarith [dist_triangle (F k) (H l k) b,dist_triangle (H l k) (c l) b]

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
