import HilbertHarmonicTypicalPoint
import HilbertHarmonic

/-! §28, lines 6657–6667. The set of typical points in the proof of
(smallabs), with the manuscript's radius r_K = min(h(K)/2, R₀^(1/6)).
By (typ) and Chebyshev the points with |S| > r_K √R₀ or
|M₀ F_J(S)| > (log K)^(3/2) R₀⁵ have mass O(1/r_K² + 1/R₀²) = o(1).
On the complement the small central values contribute o(1) to
H⁻¹ E(1_{|L| ≤ b} |M₀ L|). The weights are fixed and are not exchanged
with the cutoff. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Filter Topology QuadraticTwists.Typical QuadraticTwists.Hilbert.Density
open scoped Classical

theorem typical_radius_tendsto {h R : ℕ → ℝ} (hh : Tendsto h atTop atTop)
    (hR : Tendsto R atTop atTop) :
    Tendsto (fun n => min (h n/2) (R n^(1/6:ℝ))) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hh.eventually (eventually_ge_atTop (2*b)),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).comp hR).eventually
      (eventually_ge_atTop b)] with n h1 h2
  exact le_min (by linarith) h2

theorem typical_observables_vanish {ι : Type} {K h : ℕ → ℝ} (hK : Tendsto K atTop atTop)
    (hh : Tendsto h atTop atTop) {C D : ℝ}
    (s : ℕ → Finset ι) (w S M : ℕ → ι → ℝ)
    (hw : ∀ n, ∀ i ∈ s n, 0 ≤ w n i)
    (prime : ∀ᶠ n in atTop, ∑ i ∈ s n, w n i * S n i^2 ≤ C * Real.log (Real.log (K n)))
    (ampl : ∀ᶠ n in atTop, ∑ i ∈ s n,
      w n i * (M n i * amp ⌈Real.log (Real.log (K n))^2⌉₊ (S n i))^2 ≤
        D * Real.log (K n)^3 * Real.log (Real.log (K n))^8) :
    let R := fun n => Real.log (Real.log (K n))
    let r := fun n => min (h n/2) (R n^(1/6:ℝ))
    let p := fun n i => S n i / (r n * √(R n))
    let q := fun n i => M n i * amp ⌈R n^2⌉₊ (S n i) / (√(Real.log (K n))^3 * R n^5)
    Tendsto (fun n => ∑ i ∈ s n, w n i * p n i^2) atTop (𝓝 0) ∧
    Tendsto (fun n => ∑ i ∈ s n, w n i * q n i^2) atTop (𝓝 0) := by
  intro R r p q
  have hl : Tendsto (fun n => Real.log (K n)) atTop atTop := Real.tendsto_log_atTop.comp hK
  have hR : Tendsto R atTop atTop := Real.tendsto_log_atTop.comp hl
  have hr : Tendsto r atTop atTop := typical_radius_tendsto hh hR
  have sq (n : ℕ) (a : ι → ℝ) (b : ℝ) :
      ∑ i ∈ s n, w n i * (a i / b)^2 = (∑ i ∈ s n, w n i * a i^2) / b^2 := by
    rw [sum_div]
    exact sum_congr rfl fun i _ => by rw [div_pow,mul_div_assoc]
  have nonneg (n : ℕ) (a : ι → ℝ) : 0 ≤ ∑ i ∈ s n, w n i * a i^2 :=
    sum_nonneg fun i hi => mul_nonneg (hw n i hi) (sq_nonneg _)
  have hp : Tendsto (fun n => ∑ i ∈ s n, w n i * p n i^2) atTop (𝓝 0) := by
    have lim : Tendsto (fun n => C / r n^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hr)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
      (.of_forall fun n => nonneg n _) ?_
    filter_upwards [prime,hR.eventually (eventually_gt_atTop 0),
      hr.eventually (eventually_gt_atTop 0)] with n hn hRn hrn
    have e : C / r n^2 = C * R n / (r n * √(R n))^2 := by
      rw [mul_pow,Real.sq_sqrt hRn.le]
      field_simp
      ring
    refine (sq n (fun i => S n i) (r n * √(R n))).trans_le ?_
    rw [e]
    exact div_le_div_of_nonneg_right hn (sq_nonneg _)
  have hq : Tendsto (fun n => ∑ i ∈ s n, w n i * q n i^2) atTop (𝓝 0) := by
    have lim : Tendsto (fun n => D / R n^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hR)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
      (.of_forall fun n => nonneg n _) ?_
    filter_upwards [ampl,hR.eventually (eventually_gt_atTop 0),
      hl.eventually (eventually_gt_atTop 0)] with n hn hRn hln
    have e : D / R n^2 = D * Real.log (K n)^3 * R n^8 / (√(Real.log (K n))^3 * R n^5)^2 := by
      rw [mul_pow,← pow_mul,show 3*2 = 2*3 by norm_num,pow_mul,Real.sq_sqrt hln.le]
      field_simp
      ring
    refine (sq n (fun i => M n i * amp ⌈R n^2⌉₊ (S n i))
      (√(Real.log (K n))^3 * R n^5)).trans_le ?_
    rw [e]
    exact div_le_div_of_nonneg_right hn (sq_nonneg _)
  exact ⟨hp,hq⟩

theorem typical_set_small {ι : Type} {K h : ℕ → ℝ} (hK : Tendsto K atTop atTop)
    (hh : Tendsto h atTop atTop) {c C D mass : ℝ} (hc : 0 < c)
    (s : ℕ → Finset ι) (w S M L : ℕ → ι → ℝ) (H : ℕ → ℝ)
    (hw : ∀ n, ∀ i ∈ s n, 0 ≤ w n i)
    (hm : ∀ᶠ n in atTop, ∑ i ∈ s n, w n i ≤ mass)
    (hH : ∀ᶠ n in atTop, c * Real.log (K n) ≤ H n)
    (prime : ∀ᶠ n in atTop, ∑ i ∈ s n, w n i * S n i^2 ≤ C * Real.log (Real.log (K n)))
    (ampl : ∀ᶠ n in atTop, ∑ i ∈ s n,
      w n i * (M n i * amp ⌈Real.log (Real.log (K n))^2⌉₊ (S n i))^2 ≤
        D * Real.log (K n)^3 * Real.log (Real.log (K n))^8) :
    let R := fun n => Real.log (Real.log (K n))
    let r := fun n => min (h n/2) (R n^(1/6:ℝ))
    let p := fun n i => S n i / (r n * √(R n))
    let q := fun n i => M n i * amp ⌈R n^2⌉₊ (S n i) / (√(Real.log (K n))^3 * R n^5)
    Tendsto (fun n => ∑ i ∈ s n, w n i *
      (if i ∈ exceptional (s n) (p n) (q n) then 1 else 0)) atTop (𝓝 0) ∧
    Tendsto (fun n => ∑ i ∈ s n, w n i *
      (if i ∈ exceptional (s n) (p n) (q n) then 0 else
        if |L n i| ≤ centralThreshold (K n) (h n) then |M n i * L n i| / H n else 0))
      atTop (𝓝 0) := by
  intro R r p q
  have hl : Tendsto (fun n => Real.log (K n)) atTop atTop := Real.tendsto_log_atTop.comp hK
  have hR : Tendsto R atTop atTop := Real.tendsto_log_atTop.comp hl
  have hr : Tendsto r atTop atTop := typical_radius_tendsto hh hR
  obtain ⟨hp,hq⟩ := typical_observables_vanish hK hh s w S M hw prime ampl
  refine ⟨exceptional_vanish hw hp hq,?_⟩
  obtain ⟨e,he,_,point⟩ := typical_point_small hK hh hc
  have lim : Tendsto (fun n => |e n| * mass) atTop (𝓝 0) := by
    simpa only [abs_zero,zero_mul] using (he.abs).mul_const mass
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
  · filter_upwards [hH,hl.eventually (eventually_gt_atTop 0)] with n hHn hln
    have hH0 : 0 < H n := (mul_pos hc hln).trans_le hHn
    refine sum_nonneg fun i hi => mul_nonneg (hw n i hi) ?_
    split_ifs <;> positivity
  filter_upwards [point,hm,hH,hl.eventually (eventually_gt_atTop 0),
    hR.eventually (eventually_gt_atTop 0),hr.eventually (eventually_gt_atTop 0)]
    with n hpt hmn hHn hln hRn hrn
  have hH0 : 0 < H n := (mul_pos hc hln).trans_le hHn
  have hd1 : 0 < r n * √(R n) := mul_pos hrn (Real.sqrt_pos.mpr hRn)
  have hd2 : 0 < √(Real.log (K n))^3 * R n^5 :=
    mul_pos (pow_pos (Real.sqrt_pos.mpr hln) 3) (pow_pos hRn 5)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmn (abs_nonneg (e n)))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_comm |e n|]
  refine mul_le_mul_of_nonneg_left ?_ (hw n i hi)
  by_cases hx : i ∈ exceptional (s n) (p n) (q n)
  · rw [if_pos hx]
    exact abs_nonneg _
  rw [if_neg hx]
  by_cases hL : |L n i| ≤ centralThreshold (K n) (h n)
  · rw [if_pos hL]
    have hnot : ¬ (1 < |p n i| ∨ 1 < |q n i|) := fun hor => hx (mem_filter.mpr ⟨hi,hor⟩)
    push_neg at hnot
    have h1 : |S n i| ≤ r n * √(R n) := by
      have := hnot.1
      rwa [abs_div,abs_of_pos hd1,div_le_one hd1] at this
    have h2 : |M n i * amp ⌈R n^2⌉₊ (S n i)| ≤ √(Real.log (K n))^3 * R n^5 := by
      have := hnot.2
      rwa [abs_div,abs_of_pos hd2,div_le_one hd2] at this
    refine le_trans ?_ ((hpt (S n i) (M n i) (H n) h1 h2 hHn).trans (le_abs_self _))
    rw [abs_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL (abs_nonneg _)) hH0.le
  rw [if_neg hL]
  exact abs_nonneg _

end QuadraticTwists.Hilbert.Hecke
