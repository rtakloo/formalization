import QuadraticTwists.ApplyPoisson
import QuadraticTwists.RankKernel

/-!
# The compact pieces of the differentiated kernel in §21

The double Poisson formula of §5 is stated for an arbitrary smooth
compactly supported function on the quadrant, so only the pieces specific
to the differentiated kernel are repeated here: that each compact piece
of it is smooth and compactly supported, that the pieces reassemble the
integral and the zero frequency, and that the inner Fourier series may be
evaluated piece by piece.
-/
noncomputable section
namespace QuadraticTwists.DoublePoisson.Rank
open Arithmetic Poisson Filter MeasureTheory Finset
open Arithmetic.Joint.LogTilt.RankProfile
open scoped ContDiff
variable {ι : Type} (S : Partition ι) {D E : Primitive} {Q c : ℕ}
  (J : Instance) {u v : ℕ}

theorem support_kernel (J : Instance) (j l u v c : ℕ) (p : ℝ × ℝ)
    (hp : RankKernel.F J j l u v c p ≠ 0) : 0 < p.1 ∧ 0 < p.2 := by
  by_contra h
  exact hp (if_neg h)

/-- **Each compact piece of the differentiated kernel is admissible.** -/
theorem regular (S : Partition ι) (J : Instance) (hT : 1 ≤ T J) (j l : ℕ)
    (hu : 0 < u) (hv : 0 < v) (c : ℕ) (b : ι) :
    ContDiff ℝ ∞ (cut S (RankKernel.F J j l u v c) b) ∧
      HasCompactSupport (cut S (RankKernel.F J j l u v c) b) ∧
      ∀ p, cut S (RankKernel.F J j l u v c) b p ≠ 0 → 0 < p.1 ∧ 0 < p.2 := by
  have hsm : ContDiff ℝ ∞ (fun p => (S.W b p:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (S.smooth b)
  have ht : tsupport (fun p => (S.W b p:ℂ)) ⊆ tsupport (S.W b) := by
    apply closure_mono
    exact fun p hp h => hp (by simp [h])
  exact RankKernel.smooth_cut J hT j l hu hv c _ hsm
    ((S.compact b).of_isClosed_subset (isClosed_tsupport _) ht) (ht.trans (S.quadrant b))

variable [Countable ι]

/-- **The pieces reassemble the integral of the differentiated kernel.** -/
theorem integral_sum (hgs : DiffTrace.GaussianShift) (hT : 2 < T J)
    (hK : 2 < Sieve.K J) (hell : 2 ≤ MellinBounds.ell J) (j l : ℕ)
    (hu : 0 < u) (hv : 0 < v) (c : ℕ) :
    HasSum (fun b => ∫ p, cut S (RankKernel.F J j l u v c) b p)
      (∫ p, RankKernel.F J j l u v c p) := by
  have hT1 : (1:ℝ) ≤ T J := by linarith
  let f := RankKernel.F J j l u v c
  have hs (p : ℝ × ℝ) := unit_sum S (support_kernel J j l u v c p)
  refine hasSum_integral_of_dominated_convergence (fun b p => ‖cut S f b p‖)
    (fun b => (regular S J hT1 j l hu hv c b).1.continuous.aestronglyMeasurable)
    (fun _ => Eventually.of_forall (fun _ => le_rfl))
    (Eventually.of_forall fun p => (hs p).2.summable) ?_
    (Eventually.of_forall fun p => (hs p).1)
  exact (RankKernel.integrable hgs J hT hK hell j l hu hv c).norm.congr
    (Eventually.of_forall fun p => (hs p).2.tsum_eq.symm)

/-- **The pieces reassemble the zero frequency.** -/
theorem zero_sum (hgs : DiffTrace.GaussianShift) (hT : 2 < T J)
    (hK : 2 < Sieve.K J) (hell : 2 ≤ MellinBounds.ell J) (j l : ℕ)
    (hu : 0 < u) (hv : 0 < v) (c N : ℕ) :
    HasSum (fun b => transform N (cut S (RankKernel.F J j l u v c) b) 0)
      (transform N (RankKernel.F J j l u v c) 0) := by
  have hT1 : (1:ℝ) ≤ T J := by linarith
  rw [zero_value _ (RankKernel.integrable hgs J hT hK hell j l hu hv c)]
  apply (integral_sum S J hgs hT hK hell j l hu hv c).congr_fun
  intro b
  obtain ⟨hd,hc,_⟩ := regular S J hT1 j l hu hv c b
  exact zero_value _ (hd.continuous.integrable_of_hasCompactSupport hc) _

omit [Countable ι] in
/-- **The pieces reassemble the original series.** -/
theorem original_sum (S : Partition ι) (J : Instance) (D E : Primitive) (j l : ℕ)
    (u v c : ℕ) (ha : Summable (original D E v c (RankKernel.F J j l u v c))) :
    HasSum (fun b => ∑' p, original D E v c (cut S (RankKernel.F J j l u v c) b) p)
      (∑' p, original D E v c (RankKernel.F J j l u v c) p) := by
  have hd := discrete S (fun p : ℕ × ℕ => ((p.1:ℝ),(p.2:ℝ))) _ ha
    (fun p h => support_kernel J j l u v c _ (right_ne_zero_of_mul h))
  apply hd.2.congr_fun
  intro b
  exact tsum_congr fun p => by dsimp only [original,cut]; ring

/-- The inner Fourier series of a compact piece, with the zero frequency
removed. -/
def packet (S : Partition ι) (J : Instance) (i : Period Q D) (k : Period Q E)
    (j l u v c : ℕ) [NeZero c] (b : ι) (z : ℤ × ℤ) :=
  if z = 0 then (0:ℂ) else
    P c i k v z.1 z.2 * transform (c*Q) (cut S (RankKernel.F J j l u v c) b) z

variable [NeZero c]

omit [Countable ι] in
theorem packet_sum (A : Formula) (i : Period Q D) (k : Period Q E) (hT : 1 ≤ T J)
    (j l : ℕ) (hu : 0 < u) (hv : 0 < v) (b : ι) :
    HasSum (packet S J i k j l u v c b)
      ((∑' p, original D E v c (cut S (RankKernel.F J j l u v c) b) p) -
       P c i k v 0 0 * transform (c*Q) (cut S (RankKernel.F J j l u v c) b) 0) := by
  obtain ⟨ha,hb,hc⟩ := regular S J hT j l hu hv c b
  exact nonzero A i k v _ ha hb hc

/-- **The compact pieces of the differentiated kernel add up.** -/
theorem boxes (hgs : DiffTrace.GaussianShift) (A : Formula) (i : Period Q D)
    (k : Period Q E) (hT : 2 < T J) (hK : 2 < Sieve.K J)
    (hell : 2 ≤ MellinBounds.ell J) (j l : ℕ) (hu : 0 < u) (hv : 0 < v)
    (ha : Summable (original D E v c (RankKernel.F J j l u v c))) :
    HasSum (fun b => ∑' z, packet S J i k j l u v c b z)
      ((∑' p, original D E v c (RankKernel.F J j l u v c) p) -
       P c i k v 0 0 * transform (c*Q) (RankKernel.F J j l u v c) 0) := by
  have hT1 : (1:ℝ) ≤ T J := by linarith
  apply ((original_sum S J D E j l u v c ha).sub
    ((zero_sum S J hgs hT hK hell j l hu hv c (c*Q)).mul_left (P c i k v 0 0))).congr_fun
  exact fun b => (packet_sum S J A i k hT1 j l hu hv b).tsum_eq

end QuadraticTwists.DoublePoisson.Rank
