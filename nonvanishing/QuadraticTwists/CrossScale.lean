import QuadraticTwists.CrossWalk

/-! # Normalization of the mixed main term and its moving-prime error -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Cross
open Finset Real Filter Topology Sieve TraceError PrimeMoment ShortGaussian WalkTrace
open MixedSeries (Uniform allowance baseTerm omitted)
open Offset (returns)

theorem decay (J : ℕ → Instance) (P : Finset ℕ) {a : ℝ} (H : PrimeEstimates)
    (hp : ∀ p ∈ P, Nat.Prime p) (ha : 0 < a) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hd : ∀ k, (J k).D = (J 0).D) (hf : ∀ k, forbidden (J k) P = P)
    (d : ℕ) (C : ℝ) :
    Tendsto (fun k => let A := box (J k) P a
      Offset.cost (sets J P k) d ^ d * allowance C A.X (Y (K (J k))) d / A.normalizer^2)
      atTop (𝓝 0) := by
  have hr := (Offset.ratio_limits J P H hp ha hw hd hf).1
  have hh : Tendsto (fun k => 1 / (box (J k) P a).normalizer) atTop (𝓝 0) := by
    simpa using Offset.cost_decay J P H hp ha hw hd 0
  have ht := Offset.cost_decay J P H hp ha hw hd d
  have hy := LinearGaussian.error_decay J P hw H hp d (768^d)
  have h := (((hh.add (hr.const_mul a)).mul
    (ht.add ((hy.mul hr).const_mul (2*(d:ℝ))))).const_mul ((15000:ℝ)^d*C))
  simp only [zero_mul,mul_zero,add_zero] at h
  apply h.congr
  intro k
  have hk := zero_lt_one.trans (weight_gt (J k))
  have hx : log (box (J k) P a).X = a * log (K (J k)) := log_rpow hk _
  have he : log (Y (K (J k))) = rate (K (J k)) * log (K (J k)) := log_rpow hk _
  simp only [allowance,hx,he,Offset.cost,mul_pow,div_eq_mul_inv,inv_pow]
  ring

def main (R : Pair) (P : Finset ℕ) (a : ℝ) (D E : Twist) (i j : ℕ) :=
  mainTerm (box (first R) P a) (box (second R) P a) {1} (fun _ => 1)
    D E i j (mixedMain R)

def leading (R : Pair) (P : Finset ℕ) (a : ℝ) :=
  let A := box (first R) P a
  Lproduct R * baseTerm R P A.X / A.normalizer^2

theorem main_bound (R : Pair) (P : Finset ℕ) {a C : ℝ} (ha : 0 < a)
    (hf : forbidden (first R) P = P) (hg : forbidden (second R) P = P)
    (hc : 0 ≤ C) (hu : Uniform R P C) (D E : Twist) (i j : ℕ)
    (hy : 1 ≤ Y (K (first R))) (hl : Y (K (first R)) ≤ K (first R)^a)
    (hb : 1 ≤ B (K (first R))) :
    let A := box (first R) P a
    |main R P a D E i j - returns D E i j P (K (first R)) * leading R P a| ≤
      |Lproduct R| * (Offset.cost (supportSet P (K (first R))) (i+j) ^ (i+j) *
        allowance C A.X (Y (K (first R))) (i+j) / A.normalizer^2) := by
  intro A
  let S := supportSet P (K (first R))
  have he : A.support = primes A.X \ P := by rw [Box.support,show forbidden A.J A.P = P from hf]
  have hs : S ⊆ A.support := by
    rw [he]
    exact sdiff_subset_sdiff (filter_subset_filter _ (range_mono
      (Nat.succ_le_succ (Nat.floor_mono hl)))) (Subset.refl _)
  have hz (U : Twist) (p : ℕ) (_ : p ∈ S) :
      |ShortGaussian.coeff U (K (first R)) p| ≤ 1/√(p:ℝ) :=
    (scale_bound U _ p).trans (div_le_self (by positivity) (one_le_sqrt.mpr hb))
  have h := walk_estimate (good_box R P a hf hg) he hc hu (valid _ _ ha) hy hs
    (fun _ h => (PrimeSum.prime_bounds (mem_sdiff.mp h).1).2) (hz D) (hz E) i j
  let v := returns D E i j P (K (first R))
  let F := applied (first R) P D E i j (mixedMain R)
  have hn := A.normalizer_pos (valid _ _ ha)
  have hid : main R P a D E i j - v * leading R P a =
      (common R A F - 4*Lproduct R*v*baseTerm R P A.X)/(4*A.normalizer*A.normalizer) := by
    simp only [main,mainTerm,WalkTrace.form,sum_singleton,one_mul,leading]
    rw [transport R P a hf hg,mixed_normalizer R P a hf hg]
    change common R A F / (4*A.normalizer*A.normalizer) - v *
      (Lproduct R * baseTerm R P A.X / A.normalizer^2) = _
    field_simp
    ring
  rw [hid,abs_div,abs_of_pos (by positivity : (0:ℝ)<4*A.normalizer*A.normalizer)]
  apply (div_le_div_of_nonneg_right h (by positivity : 0 ≤ 4*A.normalizer*A.normalizer)).trans_eq
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  unfold S A
  have hn' := (box (first R) P a).normalizer_pos (valid _ _ ha)
  field_simp
  ring

variable (U : ℕ → Pair) (P : Finset ℕ) {a : ℝ} (H : PrimeEstimates)
    (d : MixedInput.AdditiveDavenport) (hp : ∀ p ∈ P, Nat.Prime p) (ha : 0 < a)
    (hw : Tendsto (fun k => K (first (U k))) atTop atTop)
    (h₁ : ∀ k, (U k).D₁ = (U 0).D₁) (h₂ : ∀ k, (U k).D₂ = (U 0).D₂)
    (hf : ∀ k, forbidden (first (U k)) P = P) (hg : ∀ k, forbidden (second (U k)) P = P)

include H hp ha hw h₁ h₂ hf

theorem leading_converges : ∃ L : ℝ, Tendsto (fun k => leading (U k) P a) atTop (𝓝 L) := by
  have hr := (Offset.ratio_limits (Joint.left U) P H hp ha hw h₁ hf).1
  have ht := ((hr.const_mul a).pow 2).const_mul
    (Lproduct (U 0) * omitted (U 0) P / Lproduct (U 0))
  refine ⟨_,ht.congr ?_⟩
  intro k
  obtain ⟨hl,hψ⟩ := fixed_characters (h₁ k) (h₂ k)
  have hx : log (box (first (U k)) P a).X = a * log (K (first (U k))) :=
    log_rpow (zero_lt_one.trans (weight_gt _)) _
  simp only [leading,baseTerm,omitted,hl,hψ,hx,Joint.left,div_eq_mul_inv,inv_pow]
  ring

include d hg

theorem main_error (D E : Twist) (i j : ℕ) :
    Tendsto (fun k => main (U k) P a D E i j -
      returns D E i j P (K (first (U k))) * leading (U k) P a) atTop (𝓝 0) := by
  obtain ⟨C,hC,hu⟩ := MixedSeries.uniform_blocks (U 0) P hp (MixedInput.periodic_davenport d)
  have h := (decay (Joint.left U) P H hp ha hw h₁ hf (i+j) C).const_mul |Lproduct (U 0)|
  rw [mul_zero] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [LinearGaussian.short_lengths (Joint.left U) hw ha (i+j),
    hw.eventually (B_top.eventually (eventually_ge_atTop 1))] with k hl hb
  rw [Real.norm_eq_abs,← (fixed_characters (h₁ k) (h₂ k)).1]
  exact main_bound _ _ ha (hf k) (hg k) hC.le (fixed_uniform (h₁ k) (h₂ k) hu)
    D E i j hl.1 hl.2.1 hb

end QuadraticTwists.Arithmetic.Joint.Cross
