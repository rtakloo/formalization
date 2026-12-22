import QuadraticTwists.ZZTransfer
import QuadraticTwists.ZZIdentify

/-! # Proposition 21.2 for arbitrary smooth profiles on the closed interval

First pass from smooth profiles on the line to continuous profiles on
the closed interval by uniform polynomial approximation. The arithmetic
strip bounds apply with the same error over the entire interval.
The final specialization uses smoothness only on the closed interval.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve TraceError Filter Topology Finset DiffTrace
open scoped ContDiff

theorem nearby_close {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 a)) :
    ∃ C : ℝ, ∀ l : ℕ, StripClose a (taperWidth l) C g (nearby a g l) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine ⟨|C|+1, fun l => ⟨by positivity,fun x hx => ?_⟩⟩
  have hb : |g x| ≤ |C| := by
    rw [← Real.norm_eq_abs]
    exact (hC x hx).trans (le_abs_self C)
  have he := nearby_error ha hg l hx
  refine ⟨hb.trans (le_add_of_nonneg_right zero_le_one), ?_,fun _ => he⟩
  have ht : taperWidth l ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (by simp : (1:ℝ) ≤ (l:ℝ)+1) |>.trans (by norm_num)
  rw [abs_sub_comm] at he
  have h := abs_add_le (nearby a g l x - g x) (g x)
  rw [sub_add_cancel] at h
  linarith

variable (J : ℕ → Instance) (P : Finset ℕ) (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    {δ m a : ℝ} (hd : 0 ≤ δ) (hm : 0 < m) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ m*K (J k)^δ) (ha : 0 < a)
    (ha' : a < Residue.length δ)
include E hd hm hw hq

include hp ha ha' in
theorem first_continuous {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 a)) :
    converges (fun k => singleMoment (boxAt (J k) P a) (extension a g)) (sourceTest a g) :=
  fun n => pass_first J P E hp hd hm hw hq ha (nearby_close ha hg) n (nearby_source ha hg n)
    (fun l => first_smooth J P E hp hd hm hw hq ha ha' (nearby_smooth ha hg l) n)

include hp ha ha' in
theorem mixed_continuous {g f : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 a))
    (hf : ContinuousOn f (Set.Icc 0 a)) (i j : ℕ) :
    Tendsto (fun k => pairFunctional (boxAt (J k) P a) (extension a g)
      (extension a f) (power i j)) atTop (𝓝 (coeffTest a g f i j)) :=
  pass_mixed J P E hp hd hm hw hq ha (nearby_close ha hg) (nearby_close ha hf) i j
    (nearby_coeff ha hg hf i j)
    (fun l => mixed_smooth J P E hp hd hm hw hq ha ha'
      (nearby_smooth ha hg l) (nearby_smooth ha hf l) i j)

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile

namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve TraceError Filter Topology Finset
open scoped ContDiff

variable (J : ℕ → Instance) (E : PrimeEstimates) (Hs : RankReduction.SplitInputs)
    (Hi : Arithmetic.StationaryPhase.Rank.Inputs) {δ m : ℝ} (hd : 0 ≤ δ) (hm : 0 < m)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ m*K (J k)^δ)
    (rule : Residue.Leibniz)
include E Hs Hi hd hm hw hq rule

/-- Both limits, for profiles continuous on the closed interval. -/
theorem polynomial_moments_continuous (n : ℕ)
    (hsgn : ∀ᶠ k in atTop, sign (J k).F (J k).D = (-1:ℂ)^n)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) {a : ℝ}
    (ha : 0 < a) (ha' : a < Residue.length δ)
    (S : Finset ℕ) (u : ℕ → ℝ) (hs : ∀ s ∈ S, LocalIndex P s)
    (r t : ℕ → ℝ) {g f} (hg : ContinuousOn g (Set.Icc 0 a)) (hf : ContinuousOn f (Set.Icc 0 a)) :
    Tendsto (fun k => mean (J k).F (fun l =>
      (∑ s ∈ S, u s * eigen (J k).F l s) * polyY J P a (Rank.indices n) r g k l))
      atTop (𝓝 ((if 1 ∈ S then u 1 else 0) * polyM a (Rank.indices n) r g)) ∧
    Tendsto (fun k => mean (J k).F (fun l =>
      (∑ s ∈ S, u s * eigen (J k).F l s) * (polyY J P a (Rank.indices n) r g k l *
        polyY J P a (Rank.indices n) t f k l)))
      atTop (𝓝 ((if 1 ∈ S then u 1 else 0) *
        (polyM a (Rank.indices n) r g * polyM a (Rank.indices n) t f +
        Rank.inner a (polyE a (Rank.indices n) r g) (polyE a (Rank.indices n) t f)))) := by
  have tr := first_all J Hs.petersson Hs.lau DiffTrace.shift_holds Hs.coeff hw n hsgn
  have tr₂ := mixed_all_free J Hs Hi hw n hsgn
  have h₁ := first_continuous J P E hp hd hm hw hq ha ha' hg
  have h₂ := mixed_continuous J P E hp hd hm hw hq ha ha' hg hf
  refine ⟨(poly_first_continuous ha n r hg (X := J) (P := P)
    (fun j hj => first_mode_continuous J P E hp hd hm hw hq ha ha' Hs.hecke Hs.stirling
      j hg (tr j hj) h₁)).polynomial S u hs, ?_⟩
  exact (poly_mixed_continuous ha rule r t hg hf (X := J) (P := P) (n := n)
    (fun j hj i hi => mixed_mode_continuous J P hw E hp hd hm hq ha ha' Hs.hecke Hs.stirling
      j i hg hf (tr₂ j hj i hi) h₂)).polynomial S u hs

/-- Proposition 21.2. The two profiles have no endpoint conditions. -/
theorem polynomial_moments_smooth (n : ℕ)
    (hsgn : ∀ᶠ k in atTop, sign (J k).F (J k).D = (-1:ℂ)^n)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) {a : ℝ}
    (ha : 0 < a) (ha' : a < Residue.length δ)
    (S : Finset ℕ) (u : ℕ → ℝ) (hs : ∀ s ∈ S, LocalIndex P s)
    (r t : ℕ → ℝ) {g f} (hg : ContDiffOn ℝ ∞ g (Set.Icc 0 a)) (hf : ContDiffOn ℝ ∞ f (Set.Icc 0 a)) :
    Tendsto (fun k => mean (J k).F (fun l =>
      (∑ s ∈ S, u s * eigen (J k).F l s) * polyY J P a (Rank.indices n) r g k l))
      atTop (𝓝 ((if 1 ∈ S then u 1 else 0) * polyM a (Rank.indices n) r g)) ∧
    Tendsto (fun k => mean (J k).F (fun l =>
      (∑ s ∈ S, u s * eigen (J k).F l s) * (polyY J P a (Rank.indices n) r g k l *
        polyY J P a (Rank.indices n) t f k l)))
      atTop (𝓝 ((if 1 ∈ S then u 1 else 0) *
        (polyM a (Rank.indices n) r g * polyM a (Rank.indices n) t f +
        Rank.inner a (polyE a (Rank.indices n) r g) (polyE a (Rank.indices n) t f)))) := by
  exact polynomial_moments_continuous J E Hs Hi hd hm hw hq rule n hsgn P hp ha ha'
    S u hs r t hg.continuousOn hf.continuousOn

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
