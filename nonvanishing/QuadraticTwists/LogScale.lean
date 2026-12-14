import QuadraticTwists.LogWalk

/-! # Normalization and decay of the logarithmic walk error -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Offset
open Finset Real Filter Topology Sieve TraceError PrimeMoment ShortGaussian WalkTrace

variable (J : ℕ → Instance) (P : Finset ℕ) {a : ℝ}
    (H : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (ha : 0 < a) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hd : ∀ k, (J k).D = (J 0).D) (hf : ∀ k, forbidden (J k) P = P)

include H hp ha hw hd hf

theorem ratio_limits :
    Tendsto (fun k => log (K (J k)) / (box (J k) P a).normalizer) atTop
      (𝓝 ((1/a) / factor (J 0) P)) ∧
    Tendsto (fun k => (box (J k) P a).logRatio) atTop (𝓝 1) := by
  have hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ ((J 0).D.q:ℝ)*K (J k)^(0:ℝ) := by
    filter_upwards with k
    rw [hd k,rpow_zero,mul_one]
  have hm : 0 < ((J 0).D.q:ℝ) := by exact_mod_cast (J 0).D.positive
  have hc : 0 < factor (J 0) P := by
    rw [factor,hf]
    refine prod_pos fun p h => sub_pos.mpr ?_
    have hpr : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
    exact (div_lt_one (by positivity)).mpr hpr
  obtain ⟨hb,hl⟩ := normalizers J P H hp le_rfl hm ha hw hq
  refine ⟨(hb.div_const (factor (J 0) P)).congr ?_,hl⟩
  intro k
  have he : (box (J k) P a).c = factor (J 0) P := by simp only [Box.c,box,factor,hf]
  rw [Box.sizeRatio,he,mul_div_assoc,mul_div_cancel_left₀ _ hc.ne']
  rfl

omit hd in
theorem band_decay (d : ℕ) :
    Tendsto (fun k => cost (sets J P k) d ^ d *
      (band (box (J k) P a) (Y (K (J k))) d / (box (J k) P a).normalizer)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := LinearGaussian.normalizer_control J P H hp hf hw ha 0
  apply squeeze_zero' _ _ (LinearGaussian.error_decay J P hw H hp d
    (768^d * (((d:ℝ)+1) * C)))
  · filter_upwards [LinearGaussian.short_lengths J hw ha d] with k hl
    have hn := (box (J k) P a).normalizer_pos (valid _ _ ha)
    have ht : 0 ≤ band (box (J k) P a) (Y (K (J k))) d := band_nonneg hl.1 hl.2.2.1
    unfold cost; positivity
  filter_upwards [hb,LinearGaussian.short_lengths J hw ha d] with k hk hl
  let A := box (J k) P a
  obtain ⟨e,he,hh,hc,hu⟩ := hk
  rw [pow_zero,one_mul] at hu
  have hn := A.normalizer_pos (valid _ _ ha)
  have hv : band A (Y (K (J k))) d / A.normalizer ≤
      ((d:ℝ)+1) * (C * rate (K (J k))) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (d:ℝ)+1))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (band_bound A hh he hc hl.1 d hl.2.2.1) hn.le
  apply (mul_le_mul_of_nonneg_left hv
    (by unfold cost; positivity : 0 ≤ cost (sets J P k) d ^ d)).trans_eq
  rw [cost,mul_pow]
  ring

theorem loss_decay (d : ℕ) (M : ℝ) :
    Tendsto (fun k => cost (sets J P k) d ^ d *
      (loss (box (J k) P a) (Y (K (J k))) M d / (box (J k) P a).normalizer^2)) atTop (𝓝 0) := by
  have hr := (ratio_limits J P H hp ha hw hd hf).1
  have hh : Tendsto (fun k => 1 / (box (J k) P a).normalizer) atTop (𝓝 0) := by
    simpa using cost_decay J P H hp ha hw hd 0
  have hy := LinearGaussian.error_decay J P hw H hp d (768^d)
  have hb := band_decay J P H hp ha hw hf d
  have ht := ((hy.mul hr).const_mul (6*(d:ℝ))).add
    ((hb.mul ((hr.const_mul (4*a)).add (hh.const_mul (2*M)))).const_mul 4)
  simp only [zero_mul,mul_zero,add_zero] at ht
  apply ht.congr
  intro k
  have hn := (box (J k) P a).normalizer_pos (valid _ _ ha)
  have hk := zero_lt_one.trans (weight_gt (J k))
  have hx : log (box (J k) P a).X = a * log (K (J k)) := log_rpow hk _
  have he : log (Y (K (J k))) = rate (K (J k)) * log (K (J k)) := log_rpow hk _
  rw [loss,hx,he,cost,mul_pow]
  field_simp
  ring

omit H hp ha hw hd hf in
theorem log_scalar_bound (D E : Twist) (i j : ℕ) (A : Box) {M : ℝ}
    (hm : PrimeSum.Mertens M) (hx : 1 ≤ A.X) (hy : 1 ≤ Y (K A.J))
    (hl : Y (K A.J) ≤ A.X) (hd : Y (K A.J) ^ (i+j) ≤ A.X)
    (hf : forbidden A.J A.P = A.P) (hb : 1 ≤ B (K A.J)) :
    |WalkTrace.scalar A D E i j (logPiece A.J) -
      returns D E i j A.P (K A.J) * WalkTrace.scalar A D E 0 0 (logPiece A.J)| ≤
      cost (supportSet A.P (K A.J)) (i+j) ^ (i+j) *
        (loss A (Y (K A.J)) M (i+j) / A.normalizer^2) := by
  let S := supportSet A.P (K A.J)
  have hs : S ⊆ A.support := by
    rw [Box.support,hf]
    exact sdiff_subset_sdiff (filter_subset_filter _ (range_mono
      (Nat.succ_le_succ (Nat.floor_mono hl)))) (Subset.refl _)
  have ha (U : Twist) (p : ℕ) (_ : p ∈ S) :
      |ShortGaussian.coeff U (K A.J) p| ≤ 1/√(p:ℝ) :=
    (scale_bound U _ p).trans (div_le_self (by positivity) (one_le_sqrt.mpr hb))
  have h := log_estimate hm hy hs (fun _ h => (PrimeSum.prime_bounds (mem_sdiff.mp h).1).2)
    (ha D) (ha E) i j hd
  have hc : |4 * cq A.J.D| ≤ 4 := by
    have hq : 0 < (A.J.D.q:ℝ) := by exact_mod_cast A.J.D.positive
    rw [cq,abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by norm_num)
      ((div_le_one hq).mpr (by exact_mod_cast Nat.totient_le A.J.D.q))
  have hn := A.normalizer_pos hx
  have ht : 0 ≤ cost S (i+j) ^ (i+j) := by unfold cost; positivity
  have hu := loss_pos hm hy hd
  have hz := h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hu) ht)
  have he : evaluate A (logPiece A.J) = 4*cq A.J.D * unweighted A :=
    log_tensor (initial_log A)
  let r := returns D E i j A.P (K A.J)
  have hid : WalkTrace.scalar A D E i j (logPiece A.J) -
      r * WalkTrace.scalar A D E 0 0 (logPiece A.J) =
      (evaluate A (applied A.J A.P D E i j (logPiece A.J)) -
        4*cq A.J.D*r*unweighted A) / (4*A.normalizer*A.normalizer) := by
    simp only [WalkTrace.scalar,mainTerm,WalkTrace.form,sum_singleton,one_mul]
    rw [← mul_div_assoc,← sub_div]
    change (evaluate A _ - r * evaluate A (logPiece A.J)) / _ = _
    rw [he]
    ring
  rw [hid,abs_div,abs_of_pos (by positivity : (0:ℝ)<4*A.normalizer*A.normalizer)]
  apply (div_le_div_of_nonneg_right hz (by positivity : 0 ≤ 4*A.normalizer*A.normalizer)).trans_eq
  unfold S
  field_simp
  ring

theorem log_error (D E : Twist) (i j : ℕ) :
    Tendsto (fun k => let A := box (J k) P a
      WalkTrace.scalar A D E i j (logPiece (J k)) -
      returns D E i j P (K (J k)) * WalkTrace.scalar A D E 0 0 (logPiece (J k)))
      atTop (𝓝 0) := by
  obtain ⟨M,hm,_⟩ := id H
  apply squeeze_zero_norm' _ (loss_decay J P H hp ha hw hd hf (i+j) M)
  filter_upwards [LinearGaussian.short_lengths J hw ha (i+j),
    hw.eventually (B_top.eventually (eventually_ge_atTop 1))] with k hl ht
  rw [Real.norm_eq_abs]
  exact log_scalar_bound D E i j (box (J k) P a) hm (valid _ _ ha) hl.1 hl.2.1 hl.2.2.1 (hf k) ht

end QuadraticTwists.Arithmetic.Joint.Offset
