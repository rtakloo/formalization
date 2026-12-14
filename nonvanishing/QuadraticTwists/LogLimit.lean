import QuadraticTwists.LogScale

/-! # Square stability at all local indices in Lemma 16.1 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Offset
open Finset Real Filter Topology Sieve TraceError PrimeMoment ShortGaussian WalkTrace Gaussian
open Sieve.SharpDiagonal

theorem log_zero (A : Sieve.Box) (D E : Twist) :
    WalkTrace.scalar A D E 0 0 (logPiece A.J) =
      -cq A.J.D * Squarefree.logTerm A.p A.X / A.normalizer^2 := by
  have he : logPiece A.J = (-4*cq A.J.D) • piece A.J.D 0 := by
    funext n
    simp only [logPiece,WalkTrace.slope,piece,Pi.smul_apply,smul_eq_mul]
    ring
  have hv (f : ℕ → ℝ) : WalkTrace.scalar A D E 0 0 f =
      evaluate A f / (4*A.normalizer*A.normalizer) := by
    simp only [WalkTrace.scalar,mainTerm,WalkTrace.form,sum_singleton,one_mul]
    rfl
  rw [he,hv,map_smul,smul_eq_mul,mul_div_assoc,← hv,offset_eval]
  by_cases hn : A.normalizer = 0
  · simp [hn]
  field_simp
  ring

variable (J : ℕ → Instance) (P : Finset ℕ) (R : Pair) {a : ℝ}
    (E : PrimeEstimates) (d : MixedInput.AdditiveDavenport)
    (hp : ∀ p ∈ P, Nat.Prime p) (hP : ∀ k, forbidden (J k) P = P)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) (ha : 0 < a)
    (hd : ∀ k, (J k).D = (J 0).D)
    (h₁ : R.D₁.q.primeFactors ⊆ P) (h₂ : R.D₂.q.primeFactors ⊆ P)

include E hp hP hw ha hd

theorem log_zero_limit :
    Tendsto (fun k => WalkTrace.scalar (box (J k) P a) R.D₁ R.D₂ 0 0 (logPiece (J k)))
      atTop (𝓝 (-cq (J 0).D / factor (J 0) P)) := by
  have hc : 0 < factor (J 0) P := by
    rw [factor,hP]
    refine prod_pos fun p h => sub_pos.mpr ?_
    have hpr : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
    exact (div_lt_one (by positivity)).mpr hpr
  have ht := (ratio_limits J P E hp ha hw hd hP).2.const_mul (-cq (J 0).D / factor (J 0) P)
  rw [mul_one] at ht
  apply ht.congr
  intro k
  let A := box (J k) P a
  have he : A.c = factor (J 0) P := by simp only [A,Sieve.Box.c,box,factor,hP]
  change _ * A.logRatio = WalkTrace.scalar A _ _ 0 0 (logPiece A.J)
  rw [log_zero,Sieve.Box.logRatio,he,show A.J.D = (J 0).D from hd k]
  have hn := A.normalizer_pos (valid _ _ ha)
  field_simp
  ring

include d h₁ h₂

theorem log_comparison : LogComparison J P a R := by
  intro i j
  have hr := rows J R P E d hw hp h₁ h₂
  have ht := wick_limit hr.toDiffuse hr.self₁ hr.self₂ hr.cross i j
  have hz := (ht.sub_const (wick i * wick j)).mul (log_zero_limit J P R E hp hP hw ha hd)
  have hv := (log_error J P E hp ha hw hd hP R.D₁ R.D₂ i j).add hz
  rw [sub_self,zero_mul,add_zero] at hv
  apply hv.congr
  intro k
  change _ + (returns R.D₁ R.D₂ i j P (K (J k)) - _) * _ = _
  ring

theorem square_stable : Stable J J P a R.D₁ R.D₂ (fun k => squareMain (J k)) :=
  (square_iff_log J P E hp ha hw hd hP R d h₁ h₂).mpr
    (log_comparison J P R E d hp hP hw ha hd h₁ h₂)

end QuadraticTwists.Arithmetic.Joint.Offset
