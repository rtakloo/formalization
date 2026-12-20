import QuadraticTwists.RankFirstTrace
import QuadraticTwists.SimpleZeroMixed

/-! # The differentiated pair expansion of §21.1

The mixed trace of §21.1 pairs two differentiated statistics.  Each of
them has the approximate functional equation of `RankFirst.Data`, so the
product is a double Dirichlet series whose atoms are the harmonic means
of three Hecke eigenvalues.  Hecke multiplication reduces such an atom to
the first-moment atoms `trace` at the reduced indices.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankMixed
open Real Filter Finset Sieve Aggregate TraceError Joint.LogTilt.RankProfile
open RankFirst

/-- The harmonic mean of the Hecke eigenvalue at the trace index against
the two eigenvalues of the double series. -/
def tripleTrace (J : Instance) (r m n : ℕ) :=
  mean J.F (fun i => eigen J.F i r * (eigen J.F i m * eigen J.F i n))

variable {J : Instance} {j l : ℕ} {V W : ℕ → ℝ} {η A M C : ℝ}

set_option maxHeartbeats 1600000 in
/-- **The pair expansion.**  The mixed trace is the double series in the
two approximate functional equations, with the atoms `tripleTrace`. -/
theorem pair_series (H₁ : Data J j V η A M C) (H₂ : Data J l W η A M C) (r : ℕ) :
    HasSum (fun p : ℕ × ℕ => coeffV J V p.1 * coeffV J W p.2 * tripleTrace J r p.1 p.2)
      (tracePair J (value J j) (value J l) r) := by
  have hi : ∀ i : Fin J.F.d, HasSum (fun p : ℕ × ℕ =>
      weight J.F i * (eigen J.F i r *
        ((coeffV J V p.1 * eigen J.F i p.1) * (coeffV J W p.2 * eigen J.F i p.2))))
      (weight J.F i * (eigen J.F i r * (value J j i * value J l i))) := by
    intro i
    have hf := H₁.afe i
    have hg := H₂.afe i
    have hV : Summable (fun n : ℕ => |coeffV J V n * eigen J.F i n|) :=
      summable_abs_iff.mpr hf.summable
    have hW : Summable (fun n : ℕ => |coeffV J W n * eigen J.F i n|) :=
      summable_abs_iff.mpr hg.summable
    have hprod : Summable (fun p : ℕ × ℕ =>
        |coeffV J V p.1 * eigen J.F i p.1| * |coeffV J W p.2 * eigen J.F i p.2|) :=
      Summable.mul_of_nonneg hV hW (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
    have hfg : Summable (fun p : ℕ × ℕ =>
        (coeffV J V p.1 * eigen J.F i p.1) * (coeffV J W p.2 * eigen J.F i p.2)) := by
      rw [← summable_abs_iff]
      simpa only [abs_mul] using hprod
    exact ((hf.mul hg hfg).mul_left (eigen J.F i r)).mul_left (weight J.F i)
  have key : (fun p : ℕ × ℕ => coeffV J V p.1 * coeffV J W p.2 * tripleTrace J r p.1 p.2)
      = fun p : ℕ × ℕ => ∑ i, weight J.F i * (eigen J.F i r *
          ((coeffV J V p.1 * eigen J.F i p.1) * (coeffV J W p.2 * eigen J.F i p.2))) := by
    funext p
    unfold tripleTrace mean
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [key]
  unfold tracePair mean
  exact hasSum_sum fun i _ => hi i

/-- **The atoms reduce.**  Hecke multiplication writes an atom of the
double series as the first-moment atoms at the reduced indices. -/
theorem triple_hecke (H : SecondStart.Hecke) (J : Instance) (r m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) :
    tripleTrace J r m n
      = ∑ b ∈ m.divisors, if b ∣ n then trace J r (m/b*(n/b)) else 0 := by
  unfold tripleTrace trace mean
  simp_rw [H J.F _ m n hm hn, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b ∣ n
  · simp [hb]
  · simp [hb]

end QuadraticTwists.Arithmetic.RankMixed
