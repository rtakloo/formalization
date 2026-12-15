import QuadraticTwists.VarySquareLoss

/-! # Retaining the moving return coefficient in the square main term (§20.3, adapting MovingStability) -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VarySquare
open LogTilt
open Sieve Finset Real Filter Topology TraceError PrimeMoment ShortGaussian
open WalkTrace Offset LinearGaussian Sieve.MixedTransport HarmonicBox

variable (J : ℕ → Instance) (P : Finset ℕ) (a : ℝ) (x y : ℕ → ℕ → ℝ) (i j : ℕ)

theorem split_unit (k : ℕ) :
    unitTerm J P i j a x y k (squareMain (J k)) =
      Cq (J k) * unitTerm J P i j a x y k (WalkTrace.slope (J k)) -
      unitTerm J P i j a x y k (logPiece (J k)) := by
  let A := box (J k) P a
  let S := shortSet J P a k
  let L := iterate S (y k) j (iterate S (x k) i (evaluate A))
  have he (f : ℕ → ℝ) : unitTerm J P i j a x y k f = L f / (4*A.normalizer*A.normalizer) := by
    simp only [unit_eq,L,iterate_apply]; rfl
  have h : squareMain (J k) = Cq (J k) • WalkTrace.slope (J k) - logPiece (J k) := by
    funext n
    simp only [squareMain,logPiece,WalkTrace.slope,alpha,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,he,he,h,map_sub,map_smul,smul_eq_mul,sub_div,mul_div_assoc]

theorem move_index (k : ℕ) {s : ℕ} (hs : LocalIndex P s) :
    squareTerm J P a x y i j k {s} (fun _ => 1) (squareMain (J k)) =
      alpha (J k).D s * tau s * (unitTerm J P i j a x y k (squareMain (J k)) -
        log s / 2 * unitTerm J P i j a x y k (WalkTrace.slope (J k))) := by
  let A := box (J k) P a
  have hp : ∀ p ∈ shortSet J P a k, Nat.Prime p ∧ p.Coprime s := by
    intro p h
    have hpr := (Typical.Compare.small_mem h).1
    exact ⟨hpr,hpr.coprime_iff_not_dvd.mpr fun hd => (mem_sdiff.mp (mem_filter.mp h).1).2
      (mem_union_left _ (hs.2 p hpr hd))⟩
  simp only [unitTerm,squareTerm,form,sum_singleton,one_mul,← mul_div_assoc,← sub_div]
  congr 1
  simp only [paired,contract,one_mul,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => sum_congr rfl fun b hb => ?_
  obtain ⟨_,_,hn,hc⟩ := SharpDiagonal.reduced (ix_pos A m) (ix_pos A n)
    (local_index_coprime A m hs.2) (local_index_coprime A n hs.2) hb
  have ht := act_shift hp (x k) _ _ _ _
    (act_shift hp (y k) _ _ _ _ (square_shift (J k) hs.1) j) i _ hn hc
  unfold shifted insertPair
  rw [ht]
  ring

variable {a x y} {δ M : ℝ}
    (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hd : 0 ≤ δ) (hm : 0 < M) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) (ha : 0 < a)
    (hy : RowBound x y)
include E hp hd hm hw hq ha hy

theorem index_stability {s : ℕ} (hs : LocalIndex P s) :
    Tendsto (fun k => squareTerm J P a x y i j k {s} (fun _ => 1) (squareMain (J k)) -
      ret J P i j a x y k * squareTerm J P a x y 0 0 k {s} (fun _ => 1) (squareMain (J k)))
      atTop (𝓝 0) := by
  have ht := slope_discrepancy J P E hp hd hm hw hq ha hy i j
  have hz := log_discrepancy J P E hp hd hm hw hq ha hy i j
  have hc := bounded_mul_zero (constant_ratio J hd hm hw hq) ht
  have hl := (tendsto_const_nhds (x := log s / 2)).div_atTop (tendsto_log_atTop.comp hw)
  have hb : ∀ᶠ k in atTop, |alpha (J k).D s * tau s| ≤ |tau s| := by
    filter_upwards with k
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (FirstMoment.character _ _)
  have hv := (hc.sub hz).sub (hl.mul ht)
  rw [sub_zero,zero_mul,sub_zero] at hv
  apply (bounded_mul_zero hb hv).congr
  intro k
  rw [move_index J P a x y i j k hs,move_index J P a x y 0 0 k hs,split_unit,split_unit]
  have h := log_pos (weight_gt (J k))
  dsimp only [Function.comp_apply]
  field_simp
  ring

theorem sum_stability (S : Finset ℕ) (γ : ℕ → ℕ → ℝ)
    (hs : ∀ s ∈ S, LocalIndex P s) {G : ℝ} (hg : ∀ k s, |γ k s| ≤ G) :
    Tendsto (fun k => squareTerm J P a x y i j k S (γ k) (squareMain (J k)) -
      ret J P i j a x y k * squareTerm J P a x y 0 0 k S (γ k) (squareMain (J k)))
      atTop (𝓝 0) := by
  have ht := tendsto_finset_sum S (fun s h => bounded_mul_zero
    (Eventually.of_forall (fun k => hg k s)) (index_stability J P i j E hp hd hm hw hq ha hy (hs s h)))
  rw [sum_const_zero] at ht
  apply ht.congr
  intro k
  simp only [squareTerm,form,sum_singleton,one_mul,sum_div,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

end QuadraticTwists.Arithmetic.Joint.VarySquare
