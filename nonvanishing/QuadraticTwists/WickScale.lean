import QuadraticTwists.WickTransfer

/-! # The Gaussian comparison for the coefficient of Cq, at the sharp length -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Offset
open Finset Real Filter Topology Sieve TraceError PrimeMoment ShortGaussian WalkTrace

theorem band_bound (A : Box) {e y : ℝ} (hh : PrimeSum.Harmonic A e)
    (he : 0 ≤ e) (hc : 0 ≤ A.c) (hy : 1 ≤ y) (d : ℕ) (hx : y^d ≤ A.X) :
    band A y d ≤ (d+1:ℝ) * (A.c * log y + 2*e) := by
  have hp := zero_lt_one.trans_le hy
  have hv := one_le_pow₀ hy (n := d)
  have hx' := hv.trans hx
  have h₁ := (abs_le.mp (hh _ hx' le_rfl)).2
  have h₂ := (abs_le.mp (hh (A.X/y^d) ((one_le_div (by positivity)).mpr hx)
    (div_le_self (zero_le_one.trans hx') hv))).1
  rw [log_div (zero_lt_one.trans_le hx').ne' (by positivity),log_pow] at h₂
  unfold band Box.normalizer
  linarith [mul_nonneg hc (log_nonneg hy),mul_nonneg (Nat.cast_nonneg (α := ℝ) d) he]

variable (D E : Twist) (i j : ℕ)

def returns (P : Finset ℕ) (k : ℝ) :=
  mixed (supportSet P k) (ShortGaussian.coeff D k) (ShortGaussian.coeff E k) i j 1

def scaled (A : Box) := A.normalizer * WalkTrace.scalar A D E i j (WalkTrace.slope A.J)

theorem scaled_bound (A : Box) (hx : 1 ≤ A.X) (hy : 1 ≤ Y (K A.J))
    (hl : Y (K A.J) ≤ A.X) (hd : Y (K A.J) ^ (i+j) ≤ A.X)
    (hf : forbidden A.J A.P = A.P) (hb : 1 ≤ B (K A.J)) :
    |scaled D E i j A - cq A.J.D * returns D E i j A.P (K A.J)| ≤
      cost (supportSet A.P (K A.J)) (i+j) ^ (i+j) * (2 * band A (Y (K A.J)) (i+j) / A.normalizer) := by
  let S := supportSet A.P (K A.J)
  have hs : S ⊆ A.support := by
    rw [Box.support,hf]
    exact sdiff_subset_sdiff (filter_subset_filter _ (range_mono
      (Nat.succ_le_succ (Nat.floor_mono hl)))) (Subset.refl _)
  have ha (U : Twist) (p : ℕ) (_ : p ∈ S) :
      |ShortGaussian.coeff U (K A.J) p| ≤ 1/√(p:ℝ) :=
    (scale_bound U _ p).trans (div_le_self (by positivity) (one_le_sqrt.mpr hb))
  have h := return_estimate hy hs (fun _ h => (PrimeSum.prime_bounds (mem_sdiff.mp h).1).2)
    (ha D) (ha E) i j hd
  have hc : |4 * cq A.J.D| ≤ 4 := by
    have hq : 0 < (A.J.D.q:ℝ) := by exact_mod_cast A.J.D.positive
    rw [cq,abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by norm_num)
      ((div_le_one hq).mpr (by exact_mod_cast Nat.totient_le A.J.D.q))
  have hn := A.normalizer_pos hx
  have ht : 0 ≤ cost S (i+j) ^ (i+j) := by unfold cost; positivity
  have hu := band_nonneg hy hd
  have hz := h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ 2 * band A (Y (K A.J)) (i+j))) ht)
  let F := evaluate A (applied A.J A.P D E i j (WalkTrace.slope A.J))
  let r := returns D E i j A.P (K A.J)
  have he : scaled D E i j A - cq A.J.D * r =
      (F - 4 * cq A.J.D * r * A.normalizer) / (4 * A.normalizer) := by
    simp only [scaled,WalkTrace.scalar,mainTerm,WalkTrace.form,sum_singleton,one_mul]
    change A.normalizer * (F / _) - _ = _
    field_simp
    ring
  rw [he,abs_div,abs_of_pos (by positivity : (0:ℝ) < 4 * A.normalizer)]
  apply (div_le_div_of_nonneg_right hz (by positivity : 0 ≤ 4*A.normalizer)).trans_eq
  unfold S
  field_simp
  ring

variable (J : ℕ → Instance) (P : Finset ℕ) {a : ℝ}

theorem scaled_error (H : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (ha : 0 < a) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hf : ∀ k, forbidden (J k) P = P) :
    Tendsto (fun k => scaled D E i j (box (J k) P a) - cq (J k).D *
        returns D E i j P (K (J k))) atTop (𝓝 0) := by
  let d := i+j
  obtain ⟨C,hC,hb⟩ := LinearGaussian.normalizer_control J P H hp hf hw ha 0
  apply squeeze_zero_norm' _ (LinearGaussian.error_decay J P hw H hp d
    (768^d * (2 * ((d:ℝ)+1) * C)))
  filter_upwards [hb,LinearGaussian.short_lengths J hw ha d,
    hw.eventually (B_top.eventually (eventually_ge_atTop 1))] with k hk hl ht
  let A := box (J k) P a
  let y := Y (K (J k))
  obtain ⟨e,he,hh,hc,hu⟩ := hk
  rw [pow_zero,one_mul] at hu
  have hn := A.normalizer_pos (valid _ _ ha)
  have hv : 2 * band A y d / A.normalizer ≤
      2*((d:ℝ)+1) * (C * rate (K (J k))) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*((d:ℝ)+1)))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (band_bound A hh he hc hl.1 d hl.2.2.1)
        (by norm_num)) hn.le
  rw [Real.norm_eq_abs]
  apply (scaled_bound D E i j A (valid _ _ ha) hl.1 hl.2.1 hl.2.2.1 (hf k) ht).trans
  apply (mul_le_mul_of_nonneg_left hv
    (by unfold cost; positivity : 0 ≤ cost (sets J P k) d ^ d)).trans_eq
  rw [cost,mul_pow]
  ring

end QuadraticTwists.Arithmetic.Joint.Offset
