import Mathlib

/-!
# §26, TeX 5910–5951. Paired radial truncation and Mellin pole

J(r) is the integral over norm-one classes after unfolding backwards.
Thus its small-radius leading term already contains the norm-one volume.
The Mellin transform uses r^(s-1) dr and the truncated measure is dr/r.
-/

noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Filter MeasureTheory Set Asymptotics
open scoped Topology

def ttRadialCut (J : ℝ → ℂ) (T : ℝ) : ℂ :=
  ∫ r in Ioc T⁻¹ T, (r : ℂ)⁻¹ * J r

def ttRadialPole (c : ℂ) : ℝ → ℂ :=
  (Ioc (0 : ℝ) 1).indicator (fun _ => c)

def ttRadialTails (J : ℝ → ℂ) (c : ℂ) (a b : ℝ) : Prop :=
  LocallyIntegrableOn J (Ioi 0) ∧
  J =O[atTop] (fun r : ℝ => r ^ (-a)) ∧
  (fun r => J r - c) =O[𝓝[>] 0] (fun r : ℝ => r ^ b)

theorem tt_radial_pole_mellin (c : ℂ) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (ttRadialPole c) s (c / s) := by
  have he : ttRadialPole c = fun r => c • (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) r := by
    funext r
    by_cases hr : r ∈ Ioc (0 : ℝ) 1 <;> simp [ttRadialPole, hr]
  rw [he]
  refine ⟨(hasMellin_one_Ioc hs).1.const_smul c, ?_⟩
  rw [mellin_const_smul, (hasMellin_one_Ioc hs).2, smul_eq_mul, ← mul_div_assoc, mul_one]

theorem tt_radial_pole_cut (c : ℂ) {T : ℝ} (hT : 1 ≤ T) :
    ttRadialCut (ttRadialPole c) T = c * Real.log T := by
  have ht := zero_lt_one.trans_le hT
  have he : Ioc T⁻¹ T ∩ Ioc (0 : ℝ) 1 = Ioc T⁻¹ 1 := by
    rw [Ioc_inter_Ioc, max_eq_left (by positivity), min_eq_right hT]
  have hu : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT
  simp only [ttRadialCut, ttRadialPole, ← indicator_mul_right _ (fun r : ℝ => (r : ℂ)⁻¹) (fun _ => c)]
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_comm, he, integral_mul_const]
  simp_rw [← Complex.ofReal_inv]
  rw [integral_complex_ofReal, ← intervalIntegral.integral_of_le hu,
    integral_inv_of_pos (by positivity) zero_lt_one, one_div, inv_inv, mul_comm]

theorem tt_radial_exhaustion {J : ℝ → ℂ} (hJ : MellinConvergent J 0) :
    Tendsto (ttRadialCut J) atTop (𝓝 (mellin J 0)) := by
  let W := fun T : ℝ => Ioc (max T 1)⁻¹ (max T 1)
  have hm : Monotone W := by
    intro x y h
    exact Ioc_subset_Ioc (inv_anti₀ (by positivity : 0 < max x 1)
      (max_le_max h le_rfl)) (max_le_max h le_rfl)
  have hu : (⋃ T, W T) = Ioi 0 := by
    ext r
    rw [mem_iUnion]
    constructor
    · rintro ⟨T,hT⟩
      exact lt_trans (by positivity : 0 < (max T 1)⁻¹) hT.1
    · intro hr
      change 0 < r at hr
      refine ⟨max r (r⁻¹ + 1), ?_, by exact le_max_of_le_left (le_max_left _ _)⟩
      rw [inv_lt_comm₀ (by positivity) hr]
      exact lt_max_of_lt_left (lt_max_of_lt_right (by linarith))
  simp only [mellin, MellinConvergent, zero_sub, Complex.cpow_neg_one, smul_eq_mul] at hJ ⊢
  rw [← hu] at hJ ⊢
  refine (tendsto_setIntegral_of_monotone (s := W) (fun _ => measurableSet_Ioc) hm hJ).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T ht
  simp only [W, max_eq_left ht, ttRadialCut]

/-- The same number is obtained by radial truncation with polar
subtraction and by approaching zero inside the strip of convergence. -/
theorem tt_radial_finite_part {J : ℝ → ℂ} {c : ℂ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (h : ttRadialTails J c a b) :
    let C := mellin (J - ttRadialPole c) 0
    Tendsto (fun T => ttRadialCut J T - c * Real.log T) atTop (𝓝 C) ∧
    (∀ s : ℂ, 0 < s.re → s.re < a → MellinConvergent J s) ∧
    Tendsto (fun x : ℝ => mellin J x - c / x) (𝓝[>] 0) (𝓝 C) := by
  obtain ⟨hj,htop,hz⟩ := h
  let R := J - ttRadialPole c
  have hr : LocallyIntegrableOn R (Ioi 0) :=
    hj.sub (((locallyIntegrable_const c).indicator measurableSet_Ioc).locallyIntegrableOn _)
  have hrtop : R =O[atTop] (fun r : ℝ => r ^ (-a)) := by
    refine htop.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r h1
    simp [R, ttRadialPole, not_le.mpr h1]
  have hrz : R =O[𝓝[>] 0] (fun r : ℝ => r ^ (- -b)) := by
    rw [neg_neg]
    refine hz.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with r h1 h2
    have hr' : r ∈ Ioc (0 : ℝ) 1 := ⟨h1,le_of_lt h2⟩
    simp [R, ttRadialPole, hr']
  have hz1 : (0 : ℂ).re < a := ha
  have hz2 : -b < (0 : ℂ).re := neg_lt_zero.mpr hb
  have h0 := mellinConvergent_of_isBigO_rpow hr hrtop hz1 hrz hz2
  have hm (s : ℂ) (hs : 0 < s.re) (hs' : s.re < a) :
      HasMellin J s (mellin R s + c / s) := by
    have hh := hasMellin_add (mellinConvergent_of_isBigO_rpow hr hrtop hs' hrz
      (lt_trans (neg_lt_zero.mpr hb) hs)) (tt_radial_pole_mellin c hs).1
    rw [(tt_radial_pole_mellin c hs).2] at hh
    simpa only [R, Pi.sub_apply, sub_add_cancel] using hh
  refine ⟨?_, fun s hp hq => (hm s hp hq).1, ?_⟩
  · refine (tt_radial_exhaustion h0).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T ht
    have hp := zero_lt_one.trans_le ht
    have hi : IntegrableOn (fun r : ℝ => (r : ℂ)⁻¹ * ttRadialPole c r) (Ioc T⁻¹ T) := by
      have hc : ContinuousOn (fun r : ℝ => (r : ℂ)⁻¹ * c) (Icc T⁻¹ T) := by
        refine (Complex.continuous_ofReal.continuousOn.inv₀ ?_).mul continuousOn_const
        exact fun r h' => Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le (by positivity) h'.1).ne'
      simp only [ttRadialPole, ← indicator_mul_right _ (fun r : ℝ => (r : ℂ)⁻¹) (fun _ => c)]
      exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator measurableSet_Ioc
    have hi' : IntegrableOn (fun r : ℝ => (r : ℂ)⁻¹ * R r) (Ioc T⁻¹ T) := by
      simp only [MellinConvergent, zero_sub, Complex.cpow_neg_one, smul_eq_mul] at h0
      exact h0.mono_set (fun r h' => lt_trans (by positivity) h'.1)
    rw [← tt_radial_pole_cut c ht, eq_sub_iff_add_eq, ttRadialCut, ttRadialCut,
      ← integral_add hi' hi]
    simp only [R, Pi.sub_apply, ← mul_add, sub_add_cancel, ttRadialCut]
  · have ht := (mellin_differentiableAt_of_isBigO_rpow hr hrtop hz1 hrz hz2).continuousAt
    have hcast : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.continuousWithinAt
        (x := 0) (s := Ioi 0)).tendsto
    refine (ht.tendsto.comp hcast).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)]
      with x hx hx'
    rw [(hm x (by simpa using hx) (by simpa using hx')).2, add_sub_cancel_right]
    rfl

/-- For one fixed δ, the H and G tails may be completely different.
Only their leading small-radius term c = vol(C¹) Hδ(0) is shared. -/
theorem tt_paired_radial_limit {H G : ℝ → ℂ} {c : ℂ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hH : ttRadialTails H c a b) (hG : ttRadialTails G c a b) :
    ∃ C : ℂ,
      Tendsto (fun T => ttRadialCut H T + ttRadialCut G T - 2 * c * Real.log T)
        atTop (𝓝 C) ∧
      Tendsto (fun x : ℝ => mellin H x + mellin G x - 2 * c / x) (𝓝[>] 0) (𝓝 C) := by
  obtain ⟨h₁,_,h₂⟩ := tt_radial_finite_part ha hb hH
  obtain ⟨g₁,_,g₂⟩ := tt_radial_finite_part ha hb hG
  refine ⟨_, (h₁.add g₁).congr' (Eventually.of_forall fun T => ?_),
    (h₂.add g₂).congr' (Eventually.of_forall fun x => ?_)⟩
  · ring
  · ring

/-- The residue is forced by the tail, including for zero leading
coefficient. No identification of Laurent coefficients is assumed. -/
theorem tt_radial_residue_unique {J : ℝ → ℂ} {c p C : ℂ}
    (h : Tendsto (fun x : ℝ => J x - c / x) (𝓝[>] 0) (𝓝 C))
    {D : ℂ} (h' : Tendsto (fun x : ℝ => J x - p / x) (𝓝[>] 0) (𝓝 D)) :
    p = c ∧ D = C := by
  have hx : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt
      (x := 0) (s := Ioi 0)).tendsto
  have hs : Tendsto (fun _ : ℝ => p - c) (𝓝[>] 0) (𝓝 (0 * (C - D))) := by
    refine (hx.mul (h.sub h')).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx'
    have hn : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < x from hx').ne'
    field_simp
  rw [zero_mul] at hs
  have he := sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hs)
  subst p
  exact ⟨rfl, tendsto_nhds_unique h' h⟩

/-- Apply a Laurent calculation from a factored expression in the
open right strip, with the common spectral normalization A. -/
theorem tt_paired_truncation {H G : ℝ → ℂ} {c : ℂ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hH : ttRadialTails H c a b) (hG : ttRadialTails G c a b)
    {Z : ℂ → ℂ} {p A C : ℂ} (hA : A ≠ 0)
    (hz : ∀ᶠ x : ℝ in 𝓝[>] 0, Z x = mellin H x + mellin G x)
    (hct : Tendsto (fun s => (Z s - p / s) / A) (𝓝[≠] 0) (𝓝 C)) :
    p = 2 * c ∧ Tendsto (fun T =>
      (ttRadialCut H T + ttRadialCut G T - 2 * c * Real.log T) / A) atTop (𝓝 C) := by
  obtain ⟨D,ht,hm⟩ := tt_paired_radial_limit ha hb hH hG
  have hx : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.continuousWithinAt
        (x := 0) (s := Ioi 0)).tendsto
    filter_upwards [self_mem_nhdsWithin] with x h
    exact Complex.ofReal_ne_zero.mpr (show 0 < x from h).ne'
  have hm' : Tendsto (fun x : ℝ => mellin H x + mellin G x - p / x)
      (𝓝[>] 0) (𝓝 (C * A)) := by
    refine ((hct.comp hx).mul_const A).congr' ?_
    filter_upwards [hz] with x he
    simp only [Function.comp_apply, he, div_mul_cancel₀ _ hA]
  obtain ⟨hp,hd⟩ := tt_radial_residue_unique (J := fun x => mellin H x + mellin G x) hm hm'
  have hu := ht.div_const A
  rw [← hd, mul_div_cancel_right₀ _ hA] at hu
  exact ⟨hp,hu⟩

/-- For a regularized Mellin product N = s Z, derive the paired
residue and normalized limit directly from its derivative. -/
theorem tt_paired_numerator {H G : ℝ → ℂ} {c : ℂ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hH : ttRadialTails H c a b) (hG : ttRadialTails G c a b)
    {N : ℂ → ℂ} {A : ℂ} (hA : A ≠ 0) (hn : DifferentiableAt ℂ N 0)
    (hz : ∀ᶠ x : ℝ in 𝓝[>] 0, N x / x = mellin H x + mellin G x) :
    N 0 = 2 * c ∧ Tendsto (fun T =>
      (ttRadialCut H T + ttRadialCut G T - 2 * c * Real.log T) / A)
        atTop (𝓝 (deriv N 0 / A)) := by
  refine tt_paired_truncation ha hb hH hG (Z := fun s => N s / s) hA hz ?_
  refine ((hasDerivAt_iff_tendsto_slope.mp hn.hasDerivAt).div_const A).congr'
    (Eventually.of_forall fun s => ?_)
  rw [slope_def_field, sub_zero, sub_div]

/-- Match a joint Laurent calculation such as the TT product calculation
while identifying both residues separately. The inputs c and w may differ.
Only the singular terms occur here. -/
theorem tt_two_cell_truncation {H G Hw Gw : ℝ → ℂ} {c w : ℂ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hH : ttRadialTails H c a b) (hG : ttRadialTails G c a b)
    (hHw : ttRadialTails Hw w a b) (hGw : ttRadialTails Gw w a b)
    {N W : ℂ → ℂ} {A C : ℂ} (hA : A ≠ 0)
    (hn : DifferentiableAt ℂ N 0) (hw : DifferentiableAt ℂ W 0)
    (hz : ∀ᶠ x : ℝ in 𝓝[>] 0, N x / x = mellin H x + mellin G x)
    (hzw : ∀ᶠ x : ℝ in 𝓝[>] 0, W x / x = mellin Hw x + mellin Gw x)
    (hct : Tendsto (fun s => (N s / s - N 0 / s) / A + (W s / s - W 0 / s) / A)
      (𝓝[≠] 0) (𝓝 C)) :
    N 0 = 2 * c ∧ W 0 = 2 * w ∧
    Tendsto (fun T =>
      (ttRadialCut H T + ttRadialCut G T - 2 * c * Real.log T) / A +
      (ttRadialCut Hw T + ttRadialCut Gw T - 2 * w * Real.log T) / A) atTop (𝓝 C) := by
  obtain ⟨hc,ht⟩ := tt_paired_numerator ha hb hH hG hA hn hz
  obtain ⟨hw0,htw⟩ := tt_paired_numerator ha hb hHw hGw hA hw hzw
  have hlim := ((hasDerivAt_iff_tendsto_slope.mp hn.hasDerivAt).div_const A).add
    ((hasDerivAt_iff_tendsto_slope.mp hw.hasDerivAt).div_const A)
  simp only [slope_def_field, sub_zero, sub_div] at hlim hct
  rw [tendsto_nhds_unique hct hlim]
  exact ⟨hc, hw0, ht.add htw⟩

end QuadraticTwists.Hilbert.Hecke
