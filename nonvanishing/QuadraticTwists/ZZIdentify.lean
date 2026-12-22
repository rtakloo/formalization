import QuadraticTwists.ZZModeLimits
import QuadraticTwists.ZZApprox

/-! # Identification of the polynomial moments on a closed interval

First prove the identities for the finite residue pairings of smooth
profiles. Uniform polynomial approximation extends the identities on the
limiting side. All sums over derivative orders are finite throughout. -/

noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve TraceError Filter Topology Finset
open scoped ContDiff

theorem firstValue_sum {a : ℝ} (s : Finset ℕ) (r : ℕ → ℝ)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    polyM a s r g = ∑ j ∈ s, r j * firstValue a g j := by
  simp only [polyM,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have he := Residue.first (Residue.mono j) a hg
  simp only [Residue.source,Residue.weight,Residue.mono,one_pow,mul_one,one_mul] at he
  rw [firstValue_eq hg j,he]
  ring

theorem mixedValue_sum {a : ℝ} {n : ℕ} (rule : Residue.Leibniz) (r t : ℕ → ℝ)
    {g f : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) :
    polyM a (Rank.indices n) r g * polyM a (Rank.indices n) t f +
      Rank.inner a (polyE a (Rank.indices n) r g) (polyE a (Rank.indices n) t f) =
      ∑ j ∈ Rank.indices n, r j * ∑ i ∈ Rank.indices n, t i * mixedValue a g f j i := by
  let s := Rank.indices n
  have sym (U V : Rank.Kernel) : Rank.Cov a U V = Rank.Cov a V U := by
    simp only [Rank.Cov,Rank.inner,mul_comm]
  rw [← polyE_mean s r hg,← polyE_mean s t hf,← Rank.Cov,polyE_cov s r hg (polyE_cont s t hf)]
  refine sum_congr rfl fun j hj => congrArg (r j * ·) ?_
  rw [sym,polyE_cov s t hf (smooth_form_cont hg j)]
  refine sum_congr rfl fun i hi => congrArg (t i * ·) ?_
  rw [sym,Rank.Cov,Rank.boundary a hg,Rank.boundary a hf,
    mixedValue_eq hg hf,Residue.identify rule hj hi hg hf]

/-- The identity is passed to the limit at fixed derivative orders.
No uniformity in the degrees or coefficient vectors is needed. -/
theorem poly_first_continuous {X : ℕ → Instance} {P : Finset ℕ} {a : ℝ} (ha : 0 < a)
    (n : ℕ) (r : ℕ → ℝ) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 a))
    (h : ∀ j ∈ Rank.indices n, Modes X P (Y X P a j g) (firstValue a g j)) :
    Modes X P (polyY X P a (Rank.indices n) r g) (polyM a (Rank.indices n) r g) := by
  have hs := tendsto_finset_sum (Rank.indices n) fun j _ =>
    (firstValue_limit (nearby_source ha hg) j).const_mul (r j)
  have he : polyM a (Rank.indices n) r g =
      ∑ j ∈ Rank.indices n, r j * firstValue a g j :=
    tendsto_nhds_unique (nearby_polyM ha hg (Rank.indices n) r)
      (hs.congr fun l => (firstValue_sum (Rank.indices n) r (nearby_smooth ha hg l)).symm)
  rw [he]
  exact modes_sum (Rank.indices n) r (fun j => Y X P a j g) (firstValue a g) h

/-- Both polynomial profiles are approximated at the same index. The
constant and covariance terms converge separately. -/
theorem poly_mixed_continuous {X : ℕ → Instance} {P : Finset ℕ} {a : ℝ} {n : ℕ}
    (ha : 0 < a) (rule : Residue.Leibniz) (r t : ℕ → ℝ)
    {g f : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 a)) (hf : ContinuousOn f (Set.Icc 0 a))
    (h : ∀ j ∈ Rank.indices n, ∀ i ∈ Rank.indices n,
      Modes X P (fun k l => Y X P a j g k l * Y X P a i f k l) (mixedValue a g f j i)) :
    Modes X P (fun k l => polyY X P a (Rank.indices n) r g k l *
        polyY X P a (Rank.indices n) t f k l)
      (polyM a (Rank.indices n) r g * polyM a (Rank.indices n) t f +
        Rank.inner a (polyE a (Rank.indices n) r g) (polyE a (Rank.indices n) t f)) := by
  let s := Rank.indices n
  have hs := tendsto_finset_sum s fun j _ =>
    (tendsto_finset_sum s fun i _ =>
      (mixedValue_limit (nearby_coeff ha hg hf) j i).const_mul (t i)).const_mul (r j)
  have hl := ((nearby_polyM ha hg s r).mul (nearby_polyM ha hf s t)).add
    (nearby_inner ha hg hf s r t)
  have he : polyM a s r g * polyM a s t f + Rank.inner a (polyE a s r g) (polyE a s t f) =
      ∑ j ∈ s, r j * ∑ i ∈ s, t i * mixedValue a g f j i :=
    tendsto_nhds_unique hl (hs.congr fun l =>
      (mixedValue_sum (n := n) rule r t (nearby_smooth ha hg l) (nearby_smooth ha hf l)).symm)
  rw [he]
  have ht := modes_sum s r (fun j k l => ∑ i ∈ s, t i * (Y X P a j g k l * Y X P a i f k l))
    (fun j => ∑ i ∈ s, t i * mixedValue a g f j i)
    (fun j hj => modes_sum s t (fun i k l => Y X P a j g k l * Y X P a i f k l)
      (fun i => mixedValue a g f j i) (fun i hi => h j hj i hi))
  convert ht using 1
  funext k l
  simp only [polyY,s,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
