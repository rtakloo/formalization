import HilbertMollifierSharpSecond
import HilbertDensity

/-! §28 lines 6670–6684. Normalize both explicit remainders along an arbitrary
weight sequence and apply the tangent form of Cauchy–Schwarz. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real Filter Topology
open scoped Classical
set_option maxHeartbeats 1300000

theorem sharp_ratio_limits {K H P Q : ℕ → ℝ} {θ k B ε : ℝ} (hK : Tendsto K atTop atTop)
    (ht : 0 < θ) (hk : 0 < k) (he : θ + ε < 1/3) (V W A C J D : ℝ)
    (hh : ∀ᶠ n in atTop, |H n - k*log (K n^θ)| ≤ V)
    (hp : ∀ᶠ n in atTop, |P n - B*H n| ≤ W*K n^((-4:ℝ)/15))
    (hq : ∀ᶠ n in atTop, |Q n - 2*k*B*H n*(log (K n)+log (K n^θ))| ≤
      A + C*log (K n^θ) + J*H n + D*K n^(-1/3+ε)*K n^θ) :
    Tendsto (fun n => P n / H n) atTop (𝓝 B) ∧
    Tendsto (fun n => Q n / (H n)^2) atTop (𝓝 (2*B*(1+θ)/θ)) := by
  let t := fun n => (log (K n))⁻¹
  have ht0 : Tendsto t atTop (𝓝 0) := (tendsto_log_atTop.comp hK).inv_tendsto_atTop
  have hv := hK.eventually (eventually_gt_atTop (1:ℝ))
  have hH : Tendsto (fun n => H n*t n) atTop (𝓝 (k*θ)) := by
    have h : Tendsto (fun n => H n*t n - k*θ) atTop (𝓝 0) := by
      have hl := ht0.const_mul V
      rw [mul_zero] at hl
      apply squeeze_zero_norm' _ hl
      filter_upwards [hh,hv] with n hn hkn
      have hl' := log_pos hkn
      rw [log_rpow (by linarith : 0 < K n)] at hn
      rw [Real.norm_eq_abs,show H n*t n - k*θ = (H n-k*(θ*log (K n)))*t n by
        unfold t; field_simp; ring,abs_mul,abs_of_pos (show 0 < t n by unfold t; positivity)]
      exact mul_le_mul_of_nonneg_right hn (by unfold t; positivity)
    simpa using h.add_const (k*θ)
  have hP : Tendsto (fun n => P n*t n) atTop (𝓝 (B*(k*θ))) := by
    have h : Tendsto (fun n => (P n-B*H n)*t n) atTop (𝓝 0) := by
      have hl := ((wt_power_decay W).comp hK).mul ht0
      rw [mul_zero] at hl
      apply squeeze_zero_norm' _ hl
      filter_upwards [hp,hv] with n hn hv'
      have hl' := log_pos hv'
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < t n by unfold t; positivity)]
      exact mul_le_mul_of_nonneg_right hn (by unfold t; positivity)
    have hl := h.add (hH.const_mul B)
    rw [zero_add] at hl
    exact hl.congr' (Eventually.of_forall fun n => by ring)
  have hQ : Tendsto (fun n => Q n*t n^2) atTop (𝓝 (2*k*B*(k*θ)*(1+θ))) := by
    have h : Tendsto (fun n => (Q n-2*k*B*H n*(log (K n)+log (K n^θ)))*t n^2)
        atTop (𝓝 0) := by
      have hD := (tendsto_rpow_neg_atTop (show 0 < 1/3-ε-θ by linarith)).comp hK
      have hl := ((((ht0.const_mul A).add_const (C*θ)).add (hH.const_mul J)).add
        ((hD.const_mul D).mul ht0)).mul ht0
      rw [mul_zero] at hl
      apply squeeze_zero_norm' _ hl
      filter_upwards [hq,hv] with n hn hv'
      have hl' := log_pos hv'
      have hk' : 0 < K n := by linarith
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (t n))]
      refine (mul_le_mul_of_nonneg_right hn (sq_nonneg _)).trans_eq ?_
      simp only [Function.comp_apply,t,log_rpow hk',show -(1/3-ε-θ) = -1/3+ε+θ by ring,
        rpow_add hk' (-1/3+ε) θ]
      field_simp
      ring
    have hl := h.add ((hH.const_mul (2*k*B)).mul_const (1+θ))
    rw [zero_add] at hl
    refine hl.congr' ?_
    filter_upwards [hv] with n hn
    have hl' := log_pos hn
    rw [log_rpow (by linarith : 0 < K n)]
    unfold t
    field_simp
    ring
  constructor
  · have hl := hP.div hH (by positivity)
    rw [mul_div_cancel_right₀ B (by positivity : k*θ ≠ 0)] at hl
    refine hl.congr' ?_
    filter_upwards [hv] with n hn
    exact mul_div_mul_right _ _ (inv_ne_zero (log_pos hn).ne')
  · have hl := hQ.div (hH.pow 2) (by positivity)
    rw [show 2*k*B*(k*θ)*(1+θ)/(k*θ)^2 = 2*B*(1+θ)/θ by field_simp; ring] at hl
    refine hl.congr' ?_
    filter_upwards [hv] with n hn
    simp only [Pi.div_apply,mul_pow]
    exact mul_div_mul_right _ _ (pow_ne_zero 2 (inv_ne_zero (log_pos hn).ne'))

variable {F ι : Type} [Field F] [NumberField F]
local notation "I" => Ideal (𝓞 F)

theorem sharp_event_lower (T : Finset (Ideal (𝓞 F))) (hT : ∀ p ∈ T, p ≠ ⊥ ∧ p.IsPrime)
    {κ A δ M D ε θ B W J : ℝ} (hκ : 0 ≤ κ) (hk : 0 < excludedResidue T κ)
    (hd : 0 < δ) (hd' : δ ≤ 1) (ha : 0 ≤ A)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ A * Y ^ (1 - δ))
    (hp : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M)
    (he : 0 < ε) (ht : 0 < θ) (hl : θ + ε < 1/3) (hD : 0 ≤ D)
    (K C b : ℕ → ℝ) (hK : Tendsto K atTop atTop)
    (s : ℕ → Finset ι) (w L : ℕ → ι → ℝ) (f : ℕ → ι → I → ℝ) (E : ℕ → I → ℝ)
    (hw : ∀ n, ∀ i ∈ s n, 0 ≤ w n i)
    (laws : ∀ᶠ n in atTop, |C n| ≤ J ∧
      (∀ i ∈ s n, ∀ u : Places (T : Set (Ideal (𝓞 F))) (K n^θ) → ℕ,
        f n i (idealIndex u) = Primes.basis u (fun q => f n i q.val)) ∧
      sharpTTHyp T (K n^θ) (K n) (excludedResidue T κ) B (C n) (s n) (w n) (L n) (f n) (E n) ∧
      quarterBlocks T (K n) D (ε/2) (E n)) :
    let S : Set I := T
    let H := fun n => idealHarmonic S (K n^θ)
    let Y := fun n => sharpValue S (K n^θ) (f n) (L n)
    (∀ᶠ n in atTop, |(∑ i ∈ s n, w n i * Y n i) - B * H n| ≤ W*K n^((-4:ℝ)/15)) →
    Tendsto (fun n => ∑ i ∈ s n, w n i * (if b n < |L n i| then 0 else |Y n i / H n|))
      atTop (𝓝 0) →
    Moments.Lower (fun n => ∑ i ∈ s n, w n i * (if b n < |L n i| then 1 else 0))
      (B/2*θ/(1+θ)) := by
  intro S H Y first small
  let k := excludedResidue T κ
  let U := (2:ℝ)^T.card * (A + |κ|)
  let P := max M (log 2) + T.card
  let V := exp (14 * (P + 1)) * (|k| + U + U / δ)
  let A' := |2*k| * |B| * (8*V*(P+1) + 2*V*P)
  let C' := |2*k| * |B| * (8*k*(P+1) + 2*V + k*(2*P) + V)
  let D' := 4*squareErrorCost S T.finite_toSet κ A δ M (ε/2)*D
  let Q := fun n => sharpSecond S (K n^θ) (s n) (w n) (L n) (f n)
  have hv := ((tendsto_rpow_atTop ht).comp hK).eventually (eventually_ge_atTop 2)
  have hh : ∀ᶠ n in atTop, |H n - k*log (K n^θ)| ≤ V := by
    filter_upwards [hv] with n hn
    exact harmonic_estimate T hT hd hd' ha count hp _ (one_le_two.trans hn)
  have hq : ∀ᶠ n in atTop, |Q n - 2*k*B*H n*(log (K n)+log (K n^θ))| ≤
      A' + C'*log (K n^θ) + |2*k| *J*H n + D'*K n^(-1/3+ε)*K n^θ := by
    filter_upwards [hv,laws,hK.eventually (eventually_ge_atTop 1)] with n hn law hk'
    change 2 ≤ K n^θ at hn
    obtain ⟨hc,law',tt,quarter⟩ := law
    have hu : (K n^θ)^2 ≤ K n^(2/3:ℝ) := by
      rw [← rpow_mul_natCast (zero_le_one.trans hk')]
      apply rpow_le_rpow_of_exponent_le hk'
      norm_num
      linarith
    refine (sharp_second_remainder T hT hκ hd hd' ha count hp he hk' hn hu hD hc
      (s n) (w n) (L n) (f n) B (E n) law' tt quarter).trans_eq ?_
    unfold A' C' D' H V P U k S
    ring
  obtain ⟨h1,h2⟩ := sharp_ratio_limits hK ht hk hl V W A' C' (|2*k| *J) D' hh first hq
  refine Density.fixed_test s w (fun n i => Y n i / H n) (fun n i => b n < |L n i|)
    ht hw ?_ ?_ small
  · exact h1.congr' (Eventually.of_forall fun n => by simp only [sum_div,mul_div_assoc])
  · apply h2.congr'
    refine Eventually.of_forall fun n => ?_
    unfold Q sharpSecond
    simp only [sum_div]
    refine sum_congr rfl fun i _ => ?_
    unfold Y sharpValue idealMollifier sharpIdealX
    ring

end QuadraticTwists.Hilbert.Hecke
