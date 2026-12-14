import QuadraticTwists.MovingSquare
import QuadraticTwists.BoundaryEstimate

/-! # Conductor-uniform normalization of square walk errors -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve Finset Real Filter Topology TraceError PrimeMoment ShortGaussian
open WalkTrace Offset LinearGaussian

theorem factor_ratio (I : Instance) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    cq I.D ≤ 2^P.card * factor I P := by
  induction P using Finset.induction_on with
  | empty => simp [empty_test_factor]
  | @insert p P hn ih =>
    have h := hp p (mem_insert_self _ _)
    have hq : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
    have hl : alpha I.D p ^ 2 ≤ 1/2 := by
      rw [SecondStart.square_character]
      split
      · exact one_div_le_one_div_of_le (by norm_num) hq
      · norm_num
    have hc : 0 ≤ factor I P := (PrimeSum.c_bounds (box I P 1)).1
    rw [factor_insert I hn h,card_insert_of_not_mem hn,pow_succ]
    refine (ih (fun q h => hp q (mem_insert_of_mem h))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

theorem bounded_mul_zero {x z : ℕ → ℝ} {C : ℝ}
    (hx : ∀ᶠ k in atTop, |x k| ≤ C) (hz : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun k => x k * z k) atTop (𝓝 0) := by
  have h := hz.norm.const_mul C
  rw [norm_zero,mul_zero] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [hx] with k hk
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)

variable (J : ℕ → Instance) (P : Finset ℕ) {δ M a : ℝ}
    (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hd : 0 ≤ δ) (hm : 0 < M) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) (ha : 0 < a)
include E hp hd hm hw hq ha

theorem ratio_bound :
    ∀ᶠ k in atTop, |cq (J k).D * log (K (J k)) / (box (J k) P a).normalizer| ≤
      2^P.card * (1/a+1) := by
  filter_upwards [(normalizers J P E hp hd hm ha hw hq).1.eventually_lt_const
    (lt_add_one (1/a))] with k hk
  have hl := log_pos (weight_gt (J k))
  have hn := (box (J k) P a).normalizer_pos (valid _ _ ha)
  have hc : 0 ≤ cq (J k).D := by unfold cq; positivity
  rw [abs_of_nonneg (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hk.le (by positivity : 0 ≤ (2:ℝ)^P.card))
  rw [Sieve.Box.sizeRatio,← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (factor_ratio _ P hp) hl.le) hn.le

omit hd hm hq ha in
theorem walk_rate (d : ℕ) :
    Tendsto (fun k => Offset.cost (shortSet J P a k) d ^ d * rate (K (J k))) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => by unfold Offset.cost rate; positivity) _
    (error_decay J P hw E hp d (768^d))
  filter_upwards with k
  have hs : shortSet J P a k ⊆ sets J P k := by
    intro p h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    obtain ⟨hp',ho⟩ := mem_sdiff.mp h₁
    exact mem_sdiff.mpr ⟨Typical.ProductRule.prime_mem (mem_filter.mp hp').2 h₂,
      fun hh => ho (mem_union_left _ hh)⟩
  rw [Offset.cost,mul_pow,mul_assoc,mul_left_comm ((768:ℝ)^d)]
  apply mul_le_mul_of_nonneg_right _ (by unfold rate; positivity)
  exact pow_le_pow_left₀ (by positivity)
    (add_le_add (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity) le_rfl) _

theorem moving_band_decay (d : ℕ) :
    Tendsto (fun k => Offset.cost (shortSet J P a k) d ^ d *
      (Offset.band (box (J k) P a) (Y (K (J k))) d / (box (J k) P a).normalizer)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := moving_control J P E hp hd hm hw hq ha 0
  have ht := (walk_rate J P (a := a) E hp hw d).const_mul (((d:ℝ)+1)*C)
  rw [mul_zero] at ht
  apply squeeze_zero' _ _ ht
  · filter_upwards [short_lengths J hw ha d] with k hl
    have hn := (box (J k) P a).normalizer_pos (valid _ _ ha)
    have h : 0 ≤ Offset.band (box (J k) P a) (Y (K (J k))) d := band_nonneg hl.1 hl.2.2.1
    unfold Offset.cost; positivity
  filter_upwards [hb,short_lengths J hw ha d] with k hk hl
  let A := box (J k) P a
  obtain ⟨e,he,hh,hc,hu⟩ := hk
  rw [pow_zero,one_mul] at hu
  have hn := A.normalizer_pos (valid _ _ ha)
  have hv : Offset.band A (Y (K (J k))) d / A.normalizer ≤
      ((d:ℝ)+1) * (C * rate (K (J k))) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (d:ℝ)+1))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (band_bound A hh he hc hl.1 d hl.2.2.1) hn.le
  exact (mul_le_mul_of_nonneg_left hv (by unfold Offset.cost; positivity :
    0 ≤ Offset.cost (shortSet J P a k) d ^ d)).trans_eq (by ring)

end QuadraticTwists.Arithmetic.Joint.LogTilt
