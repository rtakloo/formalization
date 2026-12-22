import QuadraticTwists.ZZStrip
import QuadraticTwists.ZZSingle
import QuadraticTwists.ZZMixed

/-! # From tapered to unrestricted smooth profiles, coefficient by coefficient

Each limit is first taken at fixed approximation index. Uniform bounds
for translated strips then control the difference for the original profile.
These bounds will also apply to uniform polynomial approximations.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve Filter Topology Finset DiffTrace
open scoped ContDiff

theorem taper_close {a : ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ C : ℝ, ∀ l : ℕ, StripClose a (taperWidth l) C g (tapered a g l) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := a)).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  refine ⟨|C|, fun l => ⟨abs_nonneg _,fun x hx => ?_⟩⟩
  have hb : |g x| ≤ |C| := by
    rw [← Real.norm_eq_abs]
    exact (hC x hx).trans (le_abs_self C)
  refine ⟨hb, (tapered_abs a g l x).trans hb, fun ht => ?_⟩
  rw [tapered_eq g l ht,sub_self,abs_zero]
  exact (taperWidth_pos l).le

variable (J : ℕ → Instance) (P : Finset ℕ) (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    {δ M a : ℝ} (hd : 0 ≤ δ) (hm : 0 < M) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) (ha : 0 < a)
include E hp hd hm hw hq ha

theorem pass_first {g : ℝ → ℝ} {G : ℕ → ℝ → ℝ}
    (hc : ∃ C : ℝ, ∀ l : ℕ, StripClose a (taperWidth l) C g (G l)) (n : ℕ)
    (hl : Tendsto (fun l => sourceTest a (G l) n) atTop (𝓝 (sourceTest a g n)))
    (hb : ∀ l, Tendsto (fun k => singleMoment (boxAt (J k) P a) (extension a (G l)) n)
      atTop (𝓝 (sourceTest a (G l) n))) :
    Tendsto (fun k => singleMoment (boxAt (J k) P a) (extension a g) n)
      atTop (𝓝 (sourceTest a g n)) := by
  obtain ⟨C,hC⟩ := hc
  obtain ⟨L,_,hL⟩ := single_strip_bound J P E hd hm hw hq ha n
  have hA := common_regular J P a E hp hd hm hw hq
  refine strip_transfer hb hl (L*(a+1+6*C)) ?_
  intro l
  have hd' := taperWidth_pos l
  have hc' := (hC l).1
  filter_upwards [hL,hA.mass ha,hA.discrepancy hd'] with k hk hmass hdisc
  rw [single_closed _ _ ha g,single_closed _ _ ha (G l),mul_assoc]
  exact hk _ _ (closedProfile_past a g) (closedProfile_past a (G l)) _ (by positivity)
    (strip_eval (hA.1 k) hd'.le hmass hdisc (hC l))

theorem pass_mixed {g f : ℝ → ℝ} {G F : ℕ → ℝ → ℝ}
    (hc : ∃ C : ℝ, ∀ l : ℕ, StripClose a (taperWidth l) C g (G l))
    (hr : ∃ D : ℝ, ∀ l : ℕ, StripClose a (taperWidth l) D f (F l)) (m n : ℕ)
    (hl : Tendsto (fun l => coeffTest a (G l) (F l) m n) atTop (𝓝 (coeffTest a g f m n)))
    (hb : ∀ l, Tendsto (fun k => pairFunctional (boxAt (J k) P a) (extension a (G l))
      (extension a (F l)) (power m n)) atTop (𝓝 (coeffTest a (G l) (F l) m n))) :
    Tendsto (fun k => pairFunctional (boxAt (J k) P a) (extension a g)
      (extension a f) (power m n)) atTop (𝓝 (coeffTest a g f m n)) := by
  obtain ⟨C,hC⟩ := hc
  obtain ⟨D,hD⟩ := hr
  obtain ⟨L,_,hL⟩ := mixed_strip_bound J P E hd hm hw hq ha m n
  have hA := common_regular J P a E hp hd hm hw hq
  refine strip_transfer hb hl (L*((a+1+6*C)*D + (a+1+6*D)*C)) ?_
  intro l
  have hd' := taperWidth_pos l
  have hc' := (hC l).1
  have hr' := (hD l).1
  filter_upwards [hL,hA.mass ha,hA.discrepancy hd'] with k hk hmass hdisc
  rw [mixed_closed _ _ ha g f,mixed_closed _ _ ha (G l) (F l),mul_assoc]
  exact hk _ _ _ _ (closedProfile_past a g) (closedProfile_past a (G l))
    (closedProfile_past a f) (closedProfile_past a (F l)) _ (by positivity)
    (strip_pair_eval (hA.1 k) hd'.le hmass hdisc (hC l) (hD l))

variable (ha' : a < Residue.length δ)
include ha'

theorem first_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    converges (fun k => singleMoment (boxAt (J k) P a) (extension a g)) (sourceTest a g) :=
  fun n => pass_first J P E hp hd hm hw hq ha (taper_close hg) n (tapered_source ha hg n)
    (fun l => first_coefficients_hold J E hd hm hw hq P hp a ha ha' _ (tapered_test ha hg l) n)

theorem mixed_smooth {g f : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) (m n : ℕ) :
    Tendsto (fun k => pairFunctional (boxAt (J k) P a) (extension a g)
      (extension a f) (power m n)) atTop (𝓝 (coeffTest a g f m n)) :=
  pass_mixed J P E hp hd hm hw hq ha (taper_close hg) (taper_close hf) m n
    (tapered_coeff ha hg hf m n)
    (fun l => mixed_coefficients_hold J E hd hm hw hq P hp a ha ha' _
      (tapered_test ha hg l) _ (tapered_test ha hf l) m n)

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
