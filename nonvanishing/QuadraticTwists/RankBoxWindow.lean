import QuadraticTwists.RankApplyPoisson

/-! # Exact discarded weight on each modulus, §21.1

The reassembly of `BoxWindow` for the differentiated kernel.  Keeping a
finite window of boxes leaves exactly the kernel against the remainder of
the partition of unity, both in the lattice series and in the zero
frequency.
-/
noncomputable section
namespace QuadraticTwists.DoublePoisson.Rank
open Arithmetic Poisson Filter MeasureTheory Finset
open Arithmetic.Joint.LogTilt.RankProfile
variable {ι : Type} (S : Partition ι) {D E : Primitive} {Q c : ℕ}
  (J : Instance) {u v : ℕ}

theorem kept_sum (hgs : DiffTrace.GaussianShift) (hT : 2 < T J) (hK : 2 < Sieve.K J)
    (hell : 2 ≤ MellinBounds.ell J) (j l : ℕ) (hu : 0 < u) (hv : 0 < v)
    (c : ℕ) (W : Finset ι) :
    (∫ p, RankKernel.F J j l u v c p) -
      ∑ b ∈ W, ∫ p, cut S (RankKernel.F J j l u v c) b p =
    ∫ p, remainder S W p * RankKernel.F J j l u v c p := by
  have hT1 : (1:ℝ) ≤ T J := by linarith
  have hi (b : ι) : Integrable (cut S (RankKernel.F J j l u v c) b) := by
    obtain ⟨hd,hc,_⟩ := regular S J hT1 j l hu hv c b
    exact hd.continuous.integrable_of_hasCompactSupport hc
  rw [← integral_finset_sum W (fun b _ => hi b),
    ← integral_sub (RankKernel.integrable hgs J hT hK hell j l hu hv c)
      (integrable_finset_sum _ (fun b _ => hi b))]
  apply integral_congr_ae
  filter_upwards with p
  simp [remainder,cut,sub_mul,sum_mul]

variable [NeZero c]

theorem orig_remainder (A : Formula) (D E : Primitive) (hT : 1 ≤ T J) (j l : ℕ)
    (hu : 0 < u) (hv : 0 < v) (W : Finset ι)
    (ha : Summable (original D E v c (RankKernel.F J j l u v c))) :
    (∑' p, original D E v c (RankKernel.F J j l u v c) p) -
      ∑ b ∈ W, ∑' p, original D E v c (cut S (RankKernel.F J j l u v c) b) p =
    ∑' p, original D E v c
      (fun x => remainder S W x * RankKernel.F J j l u v c x) p := by
  have hf (b : ι) (_ : b ∈ W) :
      Summable (original D E v c (cut S (RankKernel.F J j l u v c) b)) := by
    obtain ⟨hd,hc,_⟩ := regular S J hT j l hu hv c b
    exact summable_original A _ _ _ _ hd hc
  rw [← Summable.tsum_finsetSum hf,← ha.tsum_sub (summable_sum hf)]
  apply tsum_congr
  intro p
  dsimp only [original,cut,remainder]
  rw [sub_mul,one_mul,Finset.sum_mul,mul_sub,Finset.mul_sum]

variable [Countable ι]

/-- **The exact mass of the discarded boxes.** -/
theorem packet_remainder (hgs : DiffTrace.GaussianShift) (A : Formula)
    (i : Period Q D) (k : Period Q E) (hT : 2 < T J) (hK : 2 < Sieve.K J)
    (hell : 2 ≤ MellinBounds.ell J) (j l : ℕ) (hu : 0 < u) (hv : 0 < v)
    (W : Finset ι)
    (ha : Summable (original D E v c (RankKernel.F J j l u v c))) :
    (∑' b, ∑' z, packet S J i k j l u v c b z) -
      ∑ b ∈ W, ∑' z, packet S J i k j l u v c b z =
    (∑' p, original D E v c
        (fun x => remainder S W x * RankKernel.F J j l u v c x) p) -
      P c i k v 0 0 * ∫ p, remainder S W p * RankKernel.F J j l u v c p := by
  have hT1 : (1:ℝ) ≤ T J := by linarith
  have hz (b : ι) : transform (c*Q) (cut S (RankKernel.F J j l u v c) b) 0 =
      ∫ p, cut S (RankKernel.F J j l u v c) b p := by
    obtain ⟨hd,hc,_⟩ := regular S J hT1 j l hu hv c b
    exact zero_value _ (hd.continuous.integrable_of_hasCompactSupport hc) _
  rw [(boxes S J hgs A i k hT hK hell j l hu hv ha).tsum_eq,
    zero_value _ (RankKernel.integrable hgs J hT hK hell j l hu hv c),
    ← orig_remainder S J A D E hT1 j l hu hv W ha,
    ← kept_sum S J hgs hT hK hell j l hu hv c W]
  simp_rw [(packet_sum (c:=c) S J A i k hT1 j l hu hv _).tsum_eq,hz]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

end QuadraticTwists.DoublePoisson.Rank
