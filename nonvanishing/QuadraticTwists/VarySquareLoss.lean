import QuadraticTwists.VarySquareForm

/-! # The constant and logarithmic contributions on two moving rows (§20.3, adapting MovingLoss) -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VarySquare
open LogTilt
open Sieve Finset Real Filter Topology TraceError PrimeMoment ShortGaussian
open WalkTrace Offset LinearGaussian

variable (J : ℕ → Instance) (P : Finset ℕ) {δ M a : ℝ}
    (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hd : 0 ≤ δ) (hm : 0 < M) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) (ha : 0 < a)
include E hp hd hm hw hq ha

variable {x y : ℕ → ℕ → ℝ} (hy' : RowBound x y) (i j : ℕ)

def ret (a : ℝ) (x y : ℕ → ℕ → ℝ) (k : ℕ) :=
  mixed (shortSet J P a k) (x k) (y k) i j 1

def unitTerm (a : ℝ) (x y : ℕ → ℕ → ℝ) (k : ℕ) (f : ℕ → ℝ) :=
  squareTerm J P a x y i j k {1} (fun _ => 1) f

omit E hp hd hm hw hq ha in
theorem unit_eq (k : ℕ) (f : ℕ → ℝ) :
    unitTerm J P i j a x y k f =
      evaluate (box (J k) P a) (shifted J P i j a x y k f) /
        (4*(box (J k) P a).normalizer*(box (J k) P a).normalizer) := by
  simp only [unitTerm,squareTerm,form,sum_singleton,one_mul]; rfl

include hy'

theorem log_discrepancy :
    Tendsto (fun k => unitTerm J P i j a x y k (logPiece (J k)) -
      ret J P i j a x y k * unitTerm J P 0 0 a x y k (logPiece (J k))) atTop (𝓝 0) := by
  have E' := E
  obtain ⟨m,hm',_⟩ := E'
  apply squeeze_zero_norm' _ (moving_loss J P E hp hd hm hw hq ha (i+j) m)
  filter_upwards [short_lengths J hw ha (i+j),
    hy'] with k hl hb
  let A := box (J k) P a
  let S := shortSet J P a k
  have hn := A.normalizer_pos (valid _ _ ha)
  have hh := log_estimate (A := A) hm' hl.1 (show S ⊆ A.support from filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2) (a := x k) (b := y k)
    (fun p _ => (hb p).1) (fun p _ => (hb p).2) i j hl.2.2.1
  have he : evaluate A (logPiece A.J) = 4*cq A.J.D * unweighted A := log_tensor (initial_log A)
  have hc : 0 ≤ cq A.J.D := by unfold cq; positivity
  rw [abs_of_nonneg (by positivity : 0 ≤ 4*cq A.J.D)] at hh
  rw [Real.norm_eq_abs,unit_eq,unit_eq,← mul_div_assoc,← sub_div]
  change |(evaluate A _ - ret J P i j a x y k * evaluate A (logPiece A.J)) /
    (4*A.normalizer*A.normalizer)| ≤ _
  rw [he,show ret J P i j a x y k * (4*cq A.J.D * unweighted A) =
    4*cq A.J.D * ret J P i j a x y k * unweighted A by ring,abs_div,
    abs_of_pos (by positivity : (0:ℝ)<4*A.normalizer*A.normalizer)]
  refine (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ 4*A.normalizer*A.normalizer)).trans_eq ?_
  dsimp only [A,S,box]
  ring

theorem slope_discrepancy :
    Tendsto (fun k => log (K (J k)) * (unitTerm J P i j a x y k (WalkTrace.slope (J k)) -
      ret J P i j a x y k * unitTerm J P 0 0 a x y k (WalkTrace.slope (J k)))) atTop (𝓝 0) := by
  have ht := bounded_mul_zero (ratio_bound J P E hp hd hm hw hq ha)
    (moving_band_decay J P E hp hd hm hw hq ha (i+j))
  have ht' := ht.const_mul 2
  rw [mul_zero] at ht'
  apply squeeze_zero_norm' _ ht'
  filter_upwards [short_lengths J hw ha (i+j),
    hy'] with k hl hb
  let A := box (J k) P a
  let S := shortSet J P a k
  have hn := A.normalizer_pos (valid _ _ ha)
  have hh := return_estimate (A := A) hl.1 (show S ⊆ A.support from filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2) (a := x k) (b := y k)
    (fun p _ => (hb p).1) (fun p _ => (hb p).2) i j hl.2.2.1
  have hc : 0 ≤ cq A.J.D := by unfold cq; positivity
  rw [abs_of_nonneg (by positivity : 0 ≤ 4*cq A.J.D)] at hh
  have hz : unitTerm J P 0 0 a x y k (WalkTrace.slope (J k)) = cq A.J.D / A.normalizer :=
    slope_zero A A.J.D A.J.D
  have he : unitTerm J P i j a x y k (WalkTrace.slope (J k)) -
      ret J P i j a x y k * unitTerm J P 0 0 a x y k (WalkTrace.slope (J k)) =
      (evaluate A (shifted J P i j a x y k (WalkTrace.slope (J k))) -
        4*cq A.J.D*ret J P i j a x y k*A.normalizer) / (4*A.normalizer*A.normalizer) := by
    rw [hz,unit_eq]
    change evaluate A _ / (4*A.normalizer*A.normalizer) - _ = _
    field_simp
    ring
  have hu := log_pos (weight_gt (J k))
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hu,he,abs_div,
    abs_of_pos (by positivity : (0:ℝ)<4*A.normalizer*A.normalizer)]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh
    (by positivity : 0 ≤ 4*A.normalizer*A.normalizer)) hu.le).trans_eq ?_
  dsimp only [A,S,box]
  ring

end QuadraticTwists.Arithmetic.Joint.VarySquare
