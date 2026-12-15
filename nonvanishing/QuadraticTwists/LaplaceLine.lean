import QuadraticTwists.TaperInversion

/-!
# Laplace inversion on a vertical line (§20.3)

For a smooth compactly supported real function h, put
ĥ(z) = ∫ h(u) e^{zu} du (two-sided Laplace transform). For every real c,

  h(y) = (1/2π) ∫ ĥ(c+it) e^{-(c+it)y} dt,

i.e. h(y) = (2πi)^{-1}∫_{(c)} ĥ(z) e^{-zy} dz. For c > 0 also

  ∫_0^∞ h = (1/2π) ∫ ĥ(c+it)/(c+it) dt,

i.e. (2πi)^{-1}∫_{(c)} ĥ(z)/z dz = ∫_0^∞ h. On each vertical line ĥ decays
faster than any power of |t|.

These are the two Laplace identities used in §20.3 to open the mollifier
weights (manuscript: "h(y) = (2πi)^{-1}∫_{(1)} ĥ(z)e^{-zy}dz" and
"(2πi)^{-1}∫_{(1)} ĥ(z)/z dz = ∫_0^∞ h"). They are standard analysis; here
they are **proved** from Mathlib's Fourier inversion
(`Continuous.fourier_inversion`) applied to the Schwartz function
u ↦ h(u)e^{cu}, not assumed.
-/

noncomputable section
namespace QuadraticTwists.Exceptions.Laplace
open Real MeasureTheory Complex
open scoped FourierTransform ContDiff

/-- Two-sided Laplace transform ĥ(z) = ∫ h(u) e^{zu} du. -/
def lap (h : ℝ → ℝ) (z : ℂ) : ℂ := ∫ u : ℝ, (h u : ℂ) * cexp (z * u)

/-- The tilted function u ↦ h(u)e^{cu}. -/
def tilt (h : ℝ → ℝ) (c : ℝ) (u : ℝ) : ℂ := (h u : ℂ) * cexp ((c:ℂ) * u)

lemma tilt_contDiff {h : ℝ → ℝ} (hd : ContDiff ℝ ∞ h) (c : ℝ) : ContDiff ℝ ∞ (tilt h c) := by
  unfold tilt
  refine (ofRealCLM.contDiff.comp hd).mul ?_
  refine Complex.contDiff_exp.comp ?_
  exact contDiff_const.mul ofRealCLM.contDiff

lemma tilt_support {h : ℝ → ℝ} (hs : HasCompactSupport h) (c : ℝ) :
    HasCompactSupport (tilt h c) := by
  unfold tilt
  exact (hs.comp_left Complex.ofReal_zero).mul_right

/-- The tilt as a Schwartz function. -/
def tiltS {h : ℝ → ℝ} (hd : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) (c : ℝ) :
    SchwartzMap ℝ ℂ :=
  Typical.compactSchwartz (tilt h c) (tilt_contDiff hd c) (tilt_support hs c)

/-- ĥ(c+it) is the Mathlib Fourier transform of the tilt at −t/(2π). -/
lemma lap_eq_fourier (h : ℝ → ℝ) (c t : ℝ) :
    lap h (c + t*I) = 𝓕 (tilt h c) (-t/(2*π)) := by
  rw [Real.fourierIntegral_eq', lap]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun u => ?_
  have hπ : (π:ℝ) ≠ 0 := Real.pi_ne_zero
  have hi : (-2 * π * inner u (-t/(2*π)) : ℝ) = t*u := by
    rw [RCLike.inner_apply]
    simp only [starRingEnd_apply, star_trivial]
    field_simp
  simp only [tilt, smul_eq_mul, hi]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma lap_continuous_line {h : ℝ → ℝ} (hd : ContDiff ℝ ∞ h) (hs : HasCompactSupport h)
    (c : ℝ) : Continuous fun t : ℝ => lap h (c + t*I) := by
  have hF := (SchwartzMap.fourierTransformCLM ℂ (tiltS hd hs c)).continuous
  have : (fun t : ℝ => lap h (c + t*I)) =
      (fun ξ => (SchwartzMap.fourierTransformCLM ℂ (tiltS hd hs c)) ξ) ∘ (fun t : ℝ => -t/(2*π)) := by
    funext t; simp only [Function.comp, lap_eq_fourier]; rfl
  rw [this]
  exact hF.comp (by fun_prop)

lemma lap_integrable_line {h : ℝ → ℝ} (hd : ContDiff ℝ ∞ h) (hs : HasCompactSupport h)
    (c : ℝ) : Integrable fun t : ℝ => lap h (c + t*I) := by
  have hF : Integrable (𝓕 (tilt h c)) :=
    (SchwartzMap.fourierTransformCLM ℂ (tiltS hd hs c)).integrable
  have hπ : (-(1:ℝ)/(2*π)) ≠ 0 := by
    have := Real.pi_pos; field_simp
  have := hF.comp_mul_left' hπ
  refine this.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [Function.comp, lap_eq_fourier]
  congr 1; ring

/-- **Rapid decay on vertical lines.** For each N there is C with
‖ĥ(c+it)‖ ≤ C/(1+|t|)^N. -/
theorem lap_decay {h : ℝ → ℝ} (hd : ContDiff ℝ ∞ h) (hs : HasCompactSupport h)
    (c : ℝ) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖lap h (c + t*I)‖ ≤ C / (1 + |t|)^N := by
  set G := SchwartzMap.fourierTransformCLM ℂ (tiltS hd hs c)
  set A := (SchwartzMap.seminorm ℂ 0 0) G
  set B := (SchwartzMap.seminorm ℂ N 0) G
  refine ⟨2^N * (A + (2*π)^N * B), by positivity, fun t => ?_⟩
  have hG : ∀ ξ, G ξ = 𝓕 (tilt h c) ξ := fun _ => rfl
  have h0 := SchwartzMap.norm_pow_mul_le_seminorm ℂ G 0 (-t/(2*π))
  have hN := SchwartzMap.norm_pow_mul_le_seminorm ℂ G N (-t/(2*π))
  rw [hG, ← lap_eq_fourier] at h0 hN
  simp only [pow_zero, one_mul] at h0
  have hpos : 0 < (1 + |t|)^N := by positivity
  rw [le_div_iff₀ hpos]
  have hπ : 0 < 2*π := by positivity
  have hn : ‖(-t/(2*π) : ℝ)‖ = |t|/(2*π) := by
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hπ]
  rw [hn, div_pow] at hN
  have hN' : |t|^N * ‖lap h (c + t*I)‖ ≤ (2*π)^N * B := by
    have hp : 0 < (2*π)^N := by positivity
    have := mul_le_mul_of_nonneg_left hN hp.le
    rwa [← mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ hp.ne'] at this
  -- (1+|t|)^N ≤ 2^N (1 + |t|^N)
  have hbin : (1 + |t|)^N ≤ 2^N * (1 + |t|^N) := by
    rcases le_total |t| 1 with h1 | h1
    · calc (1 + |t|)^N ≤ 2^N := pow_le_pow_left₀ (by positivity) (by linarith) N
        _ ≤ 2^N * (1 + |t|^N) := le_mul_of_one_le_right (by positivity)
            (by have := pow_nonneg (abs_nonneg t) N; linarith)
    · calc (1 + |t|)^N ≤ (2*|t|)^N := pow_le_pow_left₀ (by positivity) (by linarith) N
        _ = 2^N * |t|^N := mul_pow _ _ _
        _ ≤ 2^N * (1 + |t|^N) := by gcongr; linarith
  have hL := norm_nonneg (lap h (c + t*I))
  calc ‖lap h (c + t*I)‖ * (1 + |t|)^N ≤ ‖lap h (c + t*I)‖ * (2^N * (1 + |t|^N)) :=
        mul_le_mul_of_nonneg_left hbin hL
    _ = 2^N * (‖lap h (c + t*I)‖ + |t|^N * ‖lap h (c + t*I)‖) := by ring
    _ ≤ 2^N * (A + (2*π)^N * B) := by gcongr

/-- **Laplace inversion on the line Re z = c.**
h(y) = (1/2π)∫ ĥ(c+it) e^{−(c+it)y} dt, i.e. (2πi)^{-1}∫_{(c)} ĥ(z)e^{−zy} dz. -/
theorem laplace_inversion {h : ℝ → ℝ} (hd : ContDiff ℝ ∞ h) (hs : HasCompactSupport h)
    (c y : ℝ) :
    (h y : ℂ) = (1/(2*π) : ℝ) * ∫ t : ℝ, lap h (c + t*I) * cexp (-((c:ℂ) + t*I) * y) := by
  set F := tiltS hd hs c
  have hF : Integrable (𝓕 (tilt h c)) := (SchwartzMap.fourierTransformCLM ℂ F).integrable
  have hinv : 𝓕⁻ (𝓕 (tilt h c)) = tilt h c :=
    (tilt_contDiff hd c).continuous.fourier_inversion F.integrable hF
  have hπ : (2*π:ℝ) ≠ 0 := by positivity
  have hy : (h y : ℂ) = tilt h c y * cexp (-((c:ℂ) * y)) := by
    simp only [tilt, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  rw [hy, ← congrFun hinv y, Real.fourierIntegralInv_eq']
  -- substitute ξ = (−1/(2π)) t
  have hsub := Measure.integral_comp_mul_left
    (fun ξ : ℝ => cexp (↑(2 * π * inner ξ y) * I) • 𝓕 (tilt h c) ξ) (-(1:ℝ)/(2*π))
  have habs : |(-(1:ℝ)/(2*π))⁻¹| = 2*π := by
    rw [inv_div, abs_div, abs_neg, abs_one, div_one, abs_of_pos (by positivity)]
  rw [habs] at hsub
  have key : ∫ ξ : ℝ, cexp (↑(2 * π * inner ξ y) * I) • 𝓕 (tilt h c) ξ =
      (1/(2*π) : ℝ) • ∫ t : ℝ, cexp (↑(2 * π * inner ((-(1:ℝ)/(2*π)) * t) y) * I) •
        𝓕 (tilt h c) ((-(1:ℝ)/(2*π)) * t) := by
    rw [hsub, smul_smul, one_div, inv_mul_cancel₀ hπ, one_smul]
  rw [key, Complex.real_smul, mul_assoc, ← integral_mul_const]
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  have harg : (-(1:ℝ)/(2*π)) * t = -t/(2*π) := by ring
  have hi : (2 * π * inner (-t/(2*π)) y : ℝ) = -(t*y) := by
    rw [RCLike.inner_apply]
    simp only [starRingEnd_apply, star_trivial]
    field_simp
    ring
  have he : cexp (↑(-(t*y)) * I) * cexp (-((c:ℂ) * y)) = cexp (-((c:ℂ) + t*I) * y) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only
  rw [harg, ← lap_eq_fourier, hi, smul_eq_mul, ← he]
  ring

/-- **The 1/z identity.** For c > 0,
∫_0^∞ h = (1/2π)∫ ĥ(c+it)/(c+it) dt, i.e. (2πi)^{-1}∫_{(c)} ĥ(z)/z dz = ∫_0^∞ h. -/
theorem laplace_recip {h : ℝ → ℝ} (hd : ContDiff ℝ ∞ h) (hs : HasCompactSupport h)
    {c : ℝ} (hc : 0 < c) :
    ((∫ y in Set.Ioi (0:ℝ), h y : ℝ) : ℂ) =
      (1/(2*π) : ℝ) * ∫ t : ℝ, lap h (c + t*I) / ((c:ℂ) + t*I) := by
  set L := fun t : ℝ => lap h (c + t*I)
  have hLc : Continuous L := lap_continuous_line hd hs c
  have hLi : Integrable L := lap_integrable_line hd hs c
  have hz : ∀ t : ℝ, ((c:ℂ) + t*I) ≠ 0 := by
    intro t h0
    have := congrArg Complex.re h0
    simp at this; linarith
  -- the integrand on (0,∞) × ℝ
  set f : ℝ → ℝ → ℂ := fun y t => L t * cexp (-((c:ℂ) + t*I) * y)
  have hf_meas : Continuous (Function.uncurry f) := by
    simp only [f, Function.uncurry_def]
    fun_prop
  have hexp : IntegrableOn (fun y : ℝ => Real.exp (-c * y)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hint : Integrable (Function.uncurry f) ((volume.restrict (Set.Ioi 0)).prod volume) := by
    refine Integrable.mono' (hexp.integrable.mul_prod hLi.norm) hf_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    simp only [f, Function.uncurry_def, norm_mul, Complex.norm_exp]
    have : (-((c:ℂ) + p.2*I) * p.1).re = -c * p.1 := by simp
    rw [this, mul_comm]
  -- inner integral in y
  have hinner : ∀ t : ℝ, ∫ y in Set.Ioi (0:ℝ), f y t = L t / ((c:ℂ) + t*I) := by
    intro t
    simp only [f]
    rw [integral_const_mul]
    have hre : (-((c:ℂ) + t*I)).re < 0 := by simp; linarith
    rw [integral_exp_mul_complex_Ioi hre 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [neg_div_neg_eq, mul_one_div]
  -- outer: integrate the inversion formula over (0,∞)
  have hpt : ∀ y : ℝ, (h y : ℂ) = (1/(2*π) : ℝ) * ∫ t : ℝ, f y t := fun y =>
    laplace_inversion hd hs c y
  have hhint : IntegrableOn h (Set.Ioi 0) :=
    (hd.continuous.integrable_of_hasCompactSupport hs).integrableOn
  rw [← integral_complex_ofReal]
  simp_rw [hpt]
  rw [integral_const_mul, integral_integral_swap hint]
  simp_rw [hinner]
  rfl

/-- **The limit value of the double integral** (TeX 3826–3828):
(∫_0^∞ h)² = (2π)^{-2} ∬_{ℝ²} ĥ(c+it)ĥ(c+iu)/((c+it)(c+iu)) dt du for c > 0. -/
theorem laplace_recip_sq {h : ℝ → ℝ} (hd : ContDiff ℝ ∞ h) (hs : HasCompactSupport h)
    {c : ℝ} (hc : 0 < c) :
    ((∫ y in Set.Ioi (0:ℝ), h y : ℝ) : ℂ)^2 =
      ((1/(2*π))^2 : ℝ) * ∫ q : ℝ × ℝ, lap h (c + q.1*I) / ((c:ℂ) + q.1*I) *
        (lap h (c + q.2*I) / ((c:ℂ) + q.2*I)) := by
  have hprod := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun t : ℝ => lap h (c + t*I) / ((c:ℂ) + t*I))
    (fun t : ℝ => lap h (c + t*I) / ((c:ℂ) + t*I))
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl, hprod,
    laplace_recip hd hs hc]
  push_cast
  ring

end QuadraticTwists.Exceptions.Laplace
