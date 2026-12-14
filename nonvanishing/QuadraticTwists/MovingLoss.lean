import QuadraticTwists.MovingRatio

/-! # The constant and logarithmic contributions on a moving support -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve Finset Real Filter Topology TraceError PrimeMoment ShortGaussian
open WalkTrace Offset LinearGaussian

variable (J : ℕ → Instance) (P : Finset ℕ) {δ M a : ℝ}
    (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hd : 0 ≤ δ) (hm : 0 < M) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) (ha : 0 < a)
include E hp hd hm hw hq ha

theorem moving_loss (d : ℕ) (m : ℝ) :
    Tendsto (fun k => let A := box (J k) P a
      Offset.cost (shortSet J P a k) d ^ d *
        (cq (J k).D * loss A (Y (K (J k))) m d / A.normalizer^2)) atTop (𝓝 0) := by
  have hb := moving_band_decay J P E hp hd hm hw hq ha d
  have hr := walk_rate J P (a := a) E hp hw d
  have hc := ratio_bound J P E hp hd hm hw hq ha
  have hl := (tendsto_const_nhds (x := 2*m)).div_atTop (tendsto_log_atTop.comp hw)
  have hv := (hr.const_mul (6*(d:ℝ))).add
    ((hb.mul (hl.const_add (4*a))).const_mul 4)
  rw [mul_zero,zero_mul,mul_zero,add_zero] at hv
  have ht := bounded_mul_zero hc hv
  apply ht.congr
  intro k
  have hn := (box (J k) P a).normalizer_pos (valid _ _ ha)
  have hk := zero_lt_one.trans (weight_gt (J k))
  have hx : log (box (J k) P a).X = a * log (K (J k)) := log_rpow hk _
  have he : log (Y (K (J k))) = rate (K (J k)) * log (K (J k)) := log_rpow hk _
  have hu := log_pos (weight_gt (J k))
  dsimp only [Function.comp_apply]
  rw [loss,hx,he]
  field_simp
  ring

variable {y : ℕ → ℕ → ℝ} (hy' : ∀ k p, |y k p| = |movingRow J k p|) (i j : ℕ)

def ret (a : ℝ) (y : ℕ → ℕ → ℝ) (k : ℕ) :=
  mixed (shortSet J P a k) (movingRow J k) (y k) i j 1

def unitTerm (a : ℝ) (y : ℕ → ℕ → ℝ) (k : ℕ) (f : ℕ → ℝ) :=
  squareTerm J P a y i j k {1} (fun _ => 1) f

omit E hp hd hm hw hq ha in
theorem unit_eq (k : ℕ) (f : ℕ → ℝ) :
    unitTerm J P i j a y k f =
      evaluate (box (J k) P a) (shifted J P i j a y k f) /
        (4*(box (J k) P a).normalizer*(box (J k) P a).normalizer) := by
  simp only [unitTerm,squareTerm,form,sum_singleton,one_mul]; rfl

include hy'

theorem log_discrepancy :
    Tendsto (fun k => unitTerm J P i j a y k (logPiece (J k)) -
      ret J P i j a y k * unitTerm J P 0 0 a y k (logPiece (J k))) atTop (𝓝 0) := by
  have E' := E
  obtain ⟨m,hm',_⟩ := E'
  apply squeeze_zero_norm' _ (moving_loss J P E hp hd hm hw hq ha (i+j) m)
  filter_upwards [short_lengths J hw ha (i+j),
    (B_top.comp hw).eventually (eventually_ge_atTop 1)] with k hl hb
  let A := box (J k) P a
  let S := shortSet J P a k
  have hn := A.normalizer_pos (valid _ _ ha)
  have hx (p) (_ : p ∈ S) : |movingRow J k p| ≤ 1/√(p:ℝ) :=
    (scale_bound _ _ p).trans (div_le_self (by positivity) (one_le_sqrt.mpr hb))
  have hh := log_estimate (A := A) hm' hl.1 (show S ⊆ A.support from filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2) hx (b := y k) (by simpa only [hy'] using hx) i j hl.2.2.1
  have he : evaluate A (logPiece A.J) = 4*cq A.J.D * unweighted A := log_tensor (initial_log A)
  have hc : 0 ≤ cq A.J.D := by unfold cq; positivity
  rw [abs_of_nonneg (by positivity : 0 ≤ 4*cq A.J.D)] at hh
  rw [Real.norm_eq_abs,unit_eq,unit_eq,← mul_div_assoc,← sub_div]
  change |(evaluate A _ - ret J P i j a y k * evaluate A (logPiece A.J)) /
    (4*A.normalizer*A.normalizer)| ≤ _
  rw [he,show ret J P i j a y k * (4*cq A.J.D * unweighted A) =
    4*cq A.J.D * ret J P i j a y k * unweighted A by ring,abs_div,
    abs_of_pos (by positivity : (0:ℝ)<4*A.normalizer*A.normalizer)]
  refine (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ 4*A.normalizer*A.normalizer)).trans_eq ?_
  dsimp only [A,S,box]
  ring

theorem slope_discrepancy :
    Tendsto (fun k => log (K (J k)) * (unitTerm J P i j a y k (WalkTrace.slope (J k)) -
      ret J P i j a y k * unitTerm J P 0 0 a y k (WalkTrace.slope (J k)))) atTop (𝓝 0) := by
  have ht := bounded_mul_zero (ratio_bound J P E hp hd hm hw hq ha)
    (moving_band_decay J P E hp hd hm hw hq ha (i+j))
  have ht' := ht.const_mul 2
  rw [mul_zero] at ht'
  apply squeeze_zero_norm' _ ht'
  filter_upwards [short_lengths J hw ha (i+j),
    (B_top.comp hw).eventually (eventually_ge_atTop 1)] with k hl hb
  let A := box (J k) P a
  let S := shortSet J P a k
  have hn := A.normalizer_pos (valid _ _ ha)
  have hx (p) (_ : p ∈ S) : |movingRow J k p| ≤ 1/√(p:ℝ) :=
    (scale_bound _ _ p).trans (div_le_self (by positivity) (one_le_sqrt.mpr hb))
  have hh := return_estimate (A := A) hl.1 (show S ⊆ A.support from filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2) hx (b := y k) (by simpa only [hy'] using hx) i j hl.2.2.1
  have hc : 0 ≤ cq A.J.D := by unfold cq; positivity
  rw [abs_of_nonneg (by positivity : 0 ≤ 4*cq A.J.D)] at hh
  have hz : unitTerm J P 0 0 a y k (WalkTrace.slope (J k)) = cq A.J.D / A.normalizer :=
    slope_zero A A.J.D A.J.D
  have he : unitTerm J P i j a y k (WalkTrace.slope (J k)) -
      ret J P i j a y k * unitTerm J P 0 0 a y k (WalkTrace.slope (J k)) =
      (evaluate A (shifted J P i j a y k (WalkTrace.slope (J k))) -
        4*cq A.J.D*ret J P i j a y k*A.normalizer) / (4*A.normalizer*A.normalizer) := by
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

end QuadraticTwists.Arithmetic.Joint.LogTilt
