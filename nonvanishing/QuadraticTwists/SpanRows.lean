import QuadraticTwists.SpanEnergy
import QuadraticTwists.CentralRays

/-! # Prime coordinate rows and the positive harmonic mass in Theorem 19.2 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.PrimeSpan
open Finset Filter Topology Sieve TraceError ShortGaussian Gaussian Projection Real Span
open Transfer hiding c
open LogTilt MeasureTheory Intervals
open scoped Classical

def band (X : ℝ) := primes (2*X) \ primes X
def primeAt (X : ℝ) (i : Fin (band X).card) : ℕ := ((band X).equivFin.symm i).val

theorem primeAt_spec (X : ℝ) (i : Fin (band X).card) :
    Nat.Prime (primeAt X i) ∧ (primeAt X i : ℝ) ≤ 2*X := by
  have h : primeAt X i ∈ band X := ((band X).equivFin.symm i).property
  obtain ⟨hn,hp⟩ := mem_filter.mp (mem_sdiff.mp h).1
  have hb := Nat.le_of_lt_succ (mem_range.mp hn)
  exact ⟨hp,(Nat.le_floor_iff (by
    by_contra! he
    rw [Nat.floor_of_nonpos he.le] at hb
    exact not_le_of_gt hp.pos hb)).mp hb⟩

def row (R : Pair) (h X : ℝ) (D : Ramanujan) (hw : ∀ i, 0 < weight R.F i) : Span.Row where
  n := R.F.d
  R := (band X).card
  w := weight R.F
  v t := (WithLp.equiv 2 _).symm (fun i => eigen R.F t (primeAt X i))
  x t := ‖R.X.central t‖
  y t := ‖R.Y.central t‖
  cutoff := Instance.scale (first R) h
  hw t := (hw t).le
  hx _ := norm_nonneg _
  hy _ := norm_nonneg _
  hb := mul_nonneg (rpow_nonneg (log_nonneg (weight_gt (first R)).le) _) (exp_pos _).le
  bound t i := D _ t _ (primeAt_spec X i).1

theorem above (J : Instance) (t : Fin J.F.d) {h : ℝ} (hh : 0 ≤ h)
    (hne : J.X.central t ≠ 0) (hl : 0 < centralLog J t) :
    Instance.scale J h ≤ ‖J.X.central t‖ := by
  have hx : 0 < log (K J) := log_pos (weight_gt J)
  have hu := (div_pos_iff.mp hl).resolve_right fun h => not_lt_of_ge (sqrt_nonneg _) h.2
  change log (K J) ^ (-(1/2):ℝ) * exp (-h * √(B (K J))) ≤ _
  rw [Real.rpow_def_of_pos hx,← exp_add,← Real.le_log_iff_exp_le (norm_pos_iff.mpr hne)]
  unfold B at *
  nlinarith [mul_nonneg hh (sqrt_nonneg (log (log (K J)))),hu.1]

theorem normal_half : normalMass (Set.Ioi 0) = 1/2 := by
    have he : bell = fun x : ℝ => exp (-(1/2:ℝ)*x^2) := by
      funext x; unfold bell; congr 1; ring
    rw [normalMass,he,integral_gaussian_Ioi,show π/(1/2:ℝ) = 2*π by ring]
    field_simp; ring

theorem ray_mass (U : ℕ → Pair) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (d : MixedInput.AdditiveDavenport)
    (hw : Tendsto (fun k => K (first (U k))) atTop atTop)
    (h₁ : ∀ k, (U k).D₁ = (U 0).D₁) (h₂ : ∀ k, (U k).D₂ = (U 0).D₂)
    (hω : ∀ k t, 0 < weight (U k).F t) (D : Ramanujan) (M : MethodOfMoments)
    (h : ℕ → ℝ) (hh : Tendsto h atTop atTop) (X : ℕ → ℝ) :
    ∀ᶠ k in atTop, 1/(8*10^16:ℝ) ≤
      ∑ t ∈ (row (U k) (h k) (X k) D (hω k)).good, weight (U k).F t := by
  let P := jointPlaces (U 0) 1
  letI := satoTate_probability
  have ht := harmonic_rays U P E H F d (jointPlaces_prime _ _) hw h₁ h₂
    (jointPlaces_first U h₁ 1) (jointPlaces_second U h₂ 1) hω D
    (fun _ => 1) continuous_const (fun _ => zero_le_one) M 0 0
  have hm : Intervals.localMass P (fun _ => 1) = 1 := by simp [Intervals.localMass]
  simp only [hm,normal_half,Intervals.density,mul_one] at ht
  let f := fun k => ∑ i ∈ centralRays (U k) 0 0, weight (U k).F i
  have hu : ∀ᶠ k in atTop, f k ≤ 2 := by
    filter_upwards [(mass_limit (Joint.left U) H.first.petersson hw).eventually_le_const
      (show (1:ℝ) < 2 by norm_num)] with k hk
    simp only [Transfer.total,raw_one] at hk
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => (hω k i).le).trans hk
  have hl : ∀ᶠ k in atTop, 1/(8*10^16:ℝ) < f k :=
    (le_liminf_iff (isBoundedUnder_of_eventually_le hu).isCoboundedUnder_ge
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall (show ∀ k, 0 ≤ f k from
        fun k => sum_nonneg fun i _ => (hω k i).le)))).mp ht _ (by norm_num)
  filter_upwards [hl,hh.eventually (eventually_ge_atTop 0)] with k hk hk'
  refine hk.le.trans (sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => (hω k i).le)
  intro t ht
  obtain ⟨_,hn,hx,hn',hy⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨mem_univ _,le_min (above (first (U k)) t hk' hn hx)
    (above (second (U k)) t hk' hn' hy)⟩

end QuadraticTwists.Arithmetic.Joint.PrimeSpan
