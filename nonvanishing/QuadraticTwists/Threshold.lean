import QuadraticTwists.Density
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Removing the smoothing at the detection threshold, §10
The sharp statistic stays fixed while the smoothing parameter tends to
zero after the weight limit. No convergence uniform in the parameter is used.
-/
noncomputable section
open Finset Filter Topology Real
open scoped Classical
namespace QuadraticTwists.Moments.Family

variable (F : Family) (E : F.Event)

theorem change_stat (V W : F.Stat) (k : ℕ) (h : F.total k = 1) :
    |F.leakage E V k - F.leakage E W k| ≤ √(F.second (fun t i => V t i - W t i) k) := by
  let U : F.Stat := fun t i => V t i - W t i
  let G := fun i => if i ∈ E k then (0:ℝ) else U k i
  have eq : F.leakage E V k - F.leakage E W k = ∑ i, F.w k i * G i := by
    unfold leakage mean
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    dsimp [G,U]
    split <;> ring
  rw [eq]
  apply Real.abs_le_sqrt
  have hi : (∑ i, F.w k i * G i)^2 ≤ F.total k * ∑ i, F.w k i * G i^2 := by
    unfold total mean
    apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
    · exact fun i _ => by simpa using F.nonneg k i
    · exact fun i _ => mul_nonneg (F.nonneg k i) (sq_nonneg _)
    · intros; ring
  rw [h,one_mul] at hi
  refine hi.trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (F.nonneg k i))
  unfold G U
  split
  · simpa using sq_nonneg (V k i - W k i)
  · exact le_rfl

theorem sharp_leakage (V : F.Stat) (W : ℕ → F.Stat)
    (ht : ∀ k, F.total k = 1)
    (hg : ∀ j, Tendsto (F.leakage E (W j)) atTop (𝓝 0))
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hs : ∀ j, ∀ᶠ k in atTop, F.second (fun t i => V t i - W j t i) k ≤ e j) :
    Tendsto (F.leakage E V) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he' : Tendsto (fun j => √(e j)) atTop (𝓝 0) := by simpa using he.sqrt
  obtain ⟨j,hj⟩ := (he'.eventually_lt_const (half_pos hε)).exists
  filter_upwards [hs j, (Metric.tendsto_nhds.mp (hg j)) _ (half_pos hε)] with k hk hk'
  apply lt_of_le_of_lt (dist_triangle _ (F.leakage E (W j) k) _)
  rw [Real.dist_eq]
  have hc := (F.change_stat E V (W j) k (ht k)).trans (sqrt_le_sqrt hk)
  linarith only [hc,hj,hk']

end QuadraticTwists.Moments.Family

namespace QuadraticTwists.Arithmetic.Sieve
open Squarefree Instance Moments
open scoped ContDiff
def taper (j : ℕ) (t : ℝ) :=
  smoothTransition (1+t) * smoothTransition ((1-t)*((j:ℝ)+1))

theorem taper_smooth (j : ℕ) : ContDiff ℝ ∞ (taper j) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => 1+t) := contDiff_const.add contDiff_id
  have k : ContDiff ℝ ∞ (fun t : ℝ => (1-t)*((j:ℝ)+1)) :=
    (contDiff_const.sub contDiff_id).mul contDiff_const
  exact (smoothTransition.contDiff.comp h).mul (smoothTransition.contDiff.comp k)

theorem taper_support (j : ℕ) (t : ℝ) (h : t ≤ -1 ∨ 1 ≤ t) : taper j t = 0 := by
  unfold taper
  rcases h with h|h
  · rw [smoothTransition.zero_of_nonpos (by linarith : 1+t ≤ 0),zero_mul]
  · rw [smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity : 0 ≤ (j:ℝ)+1)),mul_zero]

theorem taper_one (j : ℕ) (t : ℝ) (h : 0 ≤ t) (ht : t ≤ 1 - 1/((j:ℝ)+1)) :
    taper j t = 1 := by
  rw [taper,smoothTransition.one_of_one_le (by linarith : 1 ≤ 1+t),
    smoothTransition.one_of_one_le ((div_le_iff₀ (by positivity : 0 < (j:ℝ)+1)).mp
      (by linarith : 1/((j:ℝ)+1) ≤ 1-t)),one_mul]

def Box.smooth (B : Box) (j : ℕ) (i : Fin B.J.F.d) :=
  test B.J B.P i * mix (Squarefree.coeff B.p (fun m =>
    cut B.p B.X m * taper j (log (index B.p m) / log B.X))) B.monomial i /
      (2*B.normalizer)

variable (J : ℕ → Instance) (μ : Weights J) (P : Finset ℕ)
def smoothV (a : ℝ) (j : ℕ) : (family J μ).Stat :=
  fun k i => ((J k).X.central i).re * (box (J k) P a).smooth j i
def event (b : ℕ → ℝ) : (family J μ).Event :=
  fun k => {i | b k ≤ ‖(J k).X.central i‖}
def exceptional (a : ℝ) (j : ℕ) (T : ℕ → ℝ) : (family J μ).Event :=
  fun k => {i | T k < |(box (J k) P a).smooth j i|}

/-- Earlier arithmetic estimates still needed from §10. Each exceptional
set uses the prescribed mollifier alone. -/
structure Smoothing (a : ℝ) (b : ℕ → ℝ) : Prop where
  cost : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ j, ∀ᶠ k in atTop,
    (family J μ).second (fun t i => stat J μ P a t i - smoothV J μ P a j t i) k ≤ e j
  typical : ∀ j, ∃ T : ℕ → ℝ, Tendsto (fun k => b k*T k) atTop (𝓝 0) ∧
    Tendsto ((family J μ).mass (exceptional J μ P a j T)) atTop (𝓝 0)

theorem small_complement (a : ℝ) (b : ℕ → ℝ) (j : ℕ) (T : ℕ → ℝ)
    (k : ℕ) (i : Fin (J k).F.d) (h : i ∉ event J μ b k)
    (h' : i ∉ exceptional J μ P a j T k) : |smoothV J μ P a j k i| ≤ b k*T k := by
  have hn : ‖(J k).X.central i‖ < b k := lt_of_not_ge h
  have ht : |(box (J k) P a).smooth j i| ≤ T k := le_of_not_gt h'
  rw [smoothV,abs_mul]
  exact mul_le_mul ((Complex.abs_re_le_norm _).trans hn.le) ht (abs_nonneg _)
    ((norm_nonneg _).trans hn.le)

theorem leakage_limit {a s : ℝ} {b Q : ℕ → ℝ}
    (h : Smoothing J μ P a b)
    (hQ : Tendsto Q atTop (𝓝 s)) (hs : ∀ᶠ k in atTop, (family J μ).second (stat J μ P a) k ≤ Q k) :
    Tendsto ((family J μ).leakage (event J μ b) (stat J μ P a)) atTop (𝓝 0) := by
  obtain ⟨e,he,he'⟩ := h.cost
  refine (family J μ).sharp_leakage _ _ (smoothV J μ P a) (total_one J μ) ?_ he he'
  intro j
  obtain ⟨T,ht,hbad⟩ := h.typical j
  have hh : Tendsto (family J μ).total atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun k => (total_one J μ k).symm
  refine (family J μ).leakage_tendsto_zero _ _ _ (tendsto_const_nhds (x := 2*(s+1) + 2*e j))
    ?_ hh hbad ht (Eventually.of_forall (small_complement J μ P a b j T))
  filter_upwards [he' j,hs,hQ.eventually_lt_const (show s < s+1 by linarith)] with k hk hk' hq
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_left (hk'.trans hq.le) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 2)))
  unfold Family.second Family.mean
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  dsimp only
  have hx := mul_nonneg ((family J μ).nonneg k i)
    (sq_nonneg (2*stat J μ P a k i - smoothV J μ P a j k i))
  linarith only [hx]

/-- Threshold conclusion, for example b k = log(K)^(-1/2-ε₀). The
proof applies to any b for which the indicated typical bound holds. -/
theorem threshold {δ M : ℝ} (b : ℕ → ℝ)
    (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q : ℝ) ≤ M * K (J k) ^ δ)
    (data : ∀ a : ℝ, 0 < a → a < (1-2*δ)/3 →
      RawEstimates J μ P a ∧ Smoothing J μ P a b) :
    (1-2*δ)/(4+δ) ≤ liminf ((family J μ).mass (event J μ b)) atTop := by
  obtain ⟨U,hu,hc⟩ := conductor J hm hw hq
  have hp : (family J μ).Profile (event J μ b) 1 1 (1+δ) ((1-2*δ)/3) := by
    intro a ha ha'
    obtain ⟨r,t⟩ := data a ha ha'
    obtain ⟨Q,hQ,hb⟩ := upper_square J μ P ha r hu hc
    rw [one_mul]
    exact ⟨stat J μ P a,Q,mean_limit J μ P ha r,leakage_limit J μ P t hQ hb,hQ,hb⟩
  have hh := (family J μ).single_twist (event J μ b) hd hd' hp
  rw [one_mul] at hh
  exact (family J μ).liminf_of_lower _ hh (Eventually.of_forall fun k => (total_one J μ k).le)

end QuadraticTwists.Arithmetic.Sieve
