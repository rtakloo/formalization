import QuadraticTwists.RankCandidateTrace
import QuadraticTwists.RankStationWeight

/-! # The differentiated expansion at a candidate, §21.1

The arithmetic of Lemma 6.1 — the count of candidates, the divisor
bound and the summation of the per-candidate allowance — involves the
two weights only through the value they take at the stationary point,
so `Expansion` and `summed_remainder` are the §6 statements with the
differentiated pair of weights in place of the Mellin pair.  The
assembly of a candidate out of its retained boxes is weight-free and is
reused as it stands.
-/
noncomputable section
namespace QuadraticTwists.SaddleSum.Rank
open Real Finset Arithmetic Arithmetic.Sieve Poisson DoublePoisson SaddleSum
open Arithmetic.MellinBounds (ell)
open Arithmetic.Joint.LogTilt.RankProfile (T)

variable {Q : ℕ} {B H ε : ℝ}

/-- Remaining analytic obligations for the differentiated window.  The
exterior includes noncandidate frequencies and the errors of the
initial truncation. -/
structure Expansion (J : Instance) (j l : ℕ) (B H : ℝ) {D E : Primitive}
    (i : Period Q D) (e : Period Q E) (u v : ℕ)
    (integral : Triple → ℂ) (value : ℂ) : Prop where
  omitted : ‖value - sum i e v (candidates (Q^2*v)) integral‖ ≤ H*K J^(-(2:ℝ))
  retained : ∀ t, Candidate (Q^2*v) t → coefficient i e v t ≠ 0 →
    Nonempty (Boxes B H (K J) (K J-1) Q (Q^2*v) t (integral t)
      (SaddleGeometry.Rank.weights J j l (K J-1) u Q (Q^2*v) t))

/-- The arithmetic and Fourier deductions of §21.1, conditional on the
dyadic substitutions, moment and tail estimates in `Expansion`. -/
theorem summed_remainder (h : Arithmetic.Cost.DivisorBound) (he : 0 < ε)
    (hb : 0 < B) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (J : Instance), 2 ≤ K J → ∀ (Q u v : ℕ), 0 < v →
      ((Q^2*v:ℕ):ℝ) ≤ K J → ∀ {D E : Primitive} (i : Period Q D) (e : Period Q E)
      (j l : ℕ) (I : Triple → ℂ) (V : ℂ), Expansion J j l B H i e u v I V →
      ‖V - StationWeight.Rank.rankMain J j l i e u v‖ ≤
        C * amp Q D E * K J^(-(3/2:ℝ)+ε) * ((Q^2*v:ℕ):ℝ) := by
  obtain ⟨C,hC,hc⟩ := uniform_difference h he
  let R := absorb H ε * unitCost B
  have hR : 0 < R := by
    have hu := boxConst_pos hb
    unfold R absorb unitCost
    positivity
  refine ⟨H + C*R,by positivity,?_⟩
  intro J hK Q u v hv hZ D E i e j l I V X
  let S := candidates (Q^2*v)
  let W := fun t => principalTerm (K J-1) Q (Q^2*v) t
    (SaddleGeometry.Rank.weights J j l (K J-1) u Q (Q^2*v) t)
  have hS : ∀ t ∈ S, Candidate (Q^2*v) t := fun _ ht => mem_candidates.mp ht
  have hr : ∀ t ∈ S, coefficient i e v t ≠ 0 →
      ‖I t - W t‖ ≤ allowance (K J) (R*K J^(ε/2)) Q (Q^2*v) t := by
    intro t ht hp
    exact assembled (X.retained t (hS _ ht) hp).some (by linarith) (by linarith)
      hb hH he (by linarith) (by linarith) (period_pos i) (hS _ ht)
  have hmain := hc (K J) (by linarith) Q v hv hZ i e S hS I W R hR.le hr
  have hother := X.omitted.trans
    (mul_le_mul_of_nonneg_left (absorbs i e (by linarith) he hv) hH)
  apply (norm_sub_le_norm_sub_add_norm_sub V (sum i e v S I) _).trans
  exact (add_le_add hother hmain).trans_eq (by ring)

end QuadraticTwists.SaddleSum.Rank

namespace QuadraticTwists.CandidateBoxes.Rank
open Arithmetic Arithmetic.Sieve Real Finset
open SaddleSum (Triple Piece Boxes allowance unitCost principalTerm)

/-- Specialization of the weight-free assembly to the differentiated
transformed dyadic integrals. -/
theorem build (J : Instance) (j l : ℕ) (Q u v : ℕ) (ξ : ℝ) (t : Triple)
    (w : ℤ × ℤ → ℂ) {B H : ℝ} (hh : CandidateSum.bound ≤ H)
    (h : ∀ b ∈ CandidateSum.boxes J Q v ξ t,
      CandidateBoxes.Local B (K J) Q (Q^2*v) t (CandidateSum.boxes J Q v ξ t).card
        (CandidateSum.Rank.piece J j l Q u v t b) (w b))
    (hp : ‖principalTerm (K J-1) Q (Q^2*v) t
        (SaddleGeometry.Rank.weights J j l (K J-1) u Q (Q^2*v) t -
          ∑ b ∈ CandidateSum.boxes J Q v ξ t, w b)‖ ≤
      allowance (K J) (unitCost B) Q (Q^2*v) t) :
    Nonempty (Boxes B H (K J) (K J-1) Q (Q^2*v) t
      (CandidateSum.Rank.integral J j l Q u v ξ t)
      (SaddleGeometry.Rank.weights J j l (K J-1) u Q (Q^2*v) t)) :=
  CandidateBoxes.assemble _ _ _ _ ((CandidateSum.count J Q v ξ t).trans
    (mul_le_mul_of_nonneg_right hh (sq_nonneg _))) h hp

end QuadraticTwists.CandidateBoxes.Rank
