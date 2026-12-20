import QuadraticTwists.RankOffSeries
import QuadraticTwists.Transform

/-!
# The differentiated trace after two Poisson summations

For each modulus the nonzero Fourier series is summed on each smooth
piece, the pieces are reassembled, and only then are the moduli added.
The coefficient of the zero frequency is the one of §5: it depends only
on the twist, not on the weights.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankTransform
open Real Finset Filter Topology Poisson DoublePoisson
open Sieve TraceError SecondStart OffSeries
open Arithmetic.Joint.LogTilt.RankProfile
variable {ι : Type} (S : Partition ι) (J : Instance) (j l : ℕ)

def wave (u v k : ℕ) (b : ι) (z : ℤ × ℤ) :=
  Rank.packet S J (individual (Transform.datum J)) (individual (Transform.datum J))
    j l u v (k+1) b z

def term (u v k : ℕ) := ∑' b, ∑' z, wave S J j l u v k b z
def waves (u v : ℕ) := ∑' k, term S J j l u v k
def part (u v : ℕ) := 4 * (alpha J.D u : ℂ) * outer J * waves S J j l u v
def oscillation (r : ℕ) := ∑ u ∈ r.divisors, part S J j l u (r/u)

variable [Countable ι]

/-- **The pieces and the moduli reassemble the nonzero frequencies.**
The zero frequency survives once, at the modulus `q`. -/
theorem unweighted (hgs : DiffTrace.GaussianShift) (A : Formula) (hT : 2 < T J)
    (hK : 4 ≤ Sieve.K J) (hell : 2 ≤ MellinBounds.ell J) {u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) :
    HasSum (term S J j l u v)
      ((∑' k : ℕ, ∑' p, original (Transform.datum J) (Transform.datum J) v (k+1)
        (RankKernel.F J j l u v (k+1)) p)
        - Transform.coeff J v J.D.q * (RankKernel.I₀ J j l u v:ℂ)) := by
  have hs := RankOffSeries.absolute hgs J j l (by linarith) hK hell
    (Transform.datum J) (Transform.datum J) hu hv
  apply (hs.prod.hasSum.sub
    ((Transform.coeff_sum J v).mul_right (RankKernel.I₀ J j l u v:ℂ))).congr_fun
  intro k
  rw [Transform.coeff_pos]
  exact (Rank.square_boxes (c:=k+1) S J hgs A (individual (Transform.datum J))
    rfl hT (by linarith) hell j l hu hv).tsum_eq

end QuadraticTwists.Arithmetic.RankTransform
