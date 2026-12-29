import HilbertHarmonicSphericalLaw

/-! §30, lines 6988–6996 and 7008–7016. The Plancherel mean of the
polynomial tests. The convolution test of a normalized polynomial square
in the twisted coordinate χ_v(ϖ)λ(𝔭) vanishes off the spherical part,
where the Plancherel measure is the probability law w_q dμ_ST in that
coordinate for either sign. Hence its Plancherel mean, with or without
the root number sign, is the model integral of the square up to the
uniform approximation error, and tends to it. Thus b_Ω is multiplied
by the model integral at such a place. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Polynomial Filter Topology QuadraticTwists.Arithmetic.Transfer
open QuadraticTwists.Typical
open scoped Classical
set_option maxHeartbeats 1300000

attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d) (D : MixedFamily w L)

/-- A spectral test within δ of the normalized polynomial square on the
spherical part and vanishing elsewhere has Plancherel mean within δ of
the model integral. -/
theorem harmonic_polynomial_mean_error (mass : L.D.μ (D.family.levels 0) = 1)
    (kl : ∀ r σ, ∀ v ∈ invariantSpace L.D (D.family.levels 0) σ,
      (∫ g, harmonicShell w L r g • L.D.ρ σ g v ∂L.D.μ) =
        (U r ((Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal) +
          (Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal))⁻¹) * D.x σ):ℂ) • v)
    (χ : ℝ) (hχ : |χ| = 1) (p : ℝ[X]) (M δ : ℝ) (B : SpectralTest L.D L.h)
    (off : ∀ σ, (D.label σ).1 ≠ 0 → B.A σ = 0)
    (near : ∀ σ, (D.label σ).1 = 0 →
      |B.A σ - (p.eval (χ * ((Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal) +
          (Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal))⁻¹) * D.x σ)))^2 / M| ≤ δ) :
    |(∫ σ, B.A σ ∂L.pl) - (∫ t : Set.Icc (-2:ℝ) 2, (p.eval t.val)^2
        ∂harmonicModel (Ideal.absNorm w.maximalIdeal.asIdeal)) / M| ≤ δ ∧
    (∫ σ, B.A σ * labelSign (D.label σ).2 ∂L.pl) = ∫ σ, B.A σ ∂L.pl := by
  obtain ⟨hy,hmy,-,hsg⟩ := harmonic_spherical_law w L D mass kl
  obtain ⟨-,hS,hS1,hSr,hsign⟩ := harmonic_spherical_mass w L D mass
  have hmap := hsg χ hχ
  set S : Set L.D.Ω := {σ | (D.label σ).1 = 0} with hSdef
  set y : L.D.Ω → Set.Icc (-2:ℝ) 2 := fun σ => Set.projIcc (-2:ℝ) 2 (by norm_num)
    ((Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal) +
      (Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal))⁻¹) * D.x σ) with hydef
  have hq : 2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal :=
    NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  haveI : IsProbabilityMeasure (L.pl.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hS1⟩
  haveI := harmonic_model_probability hq
  have hsc : Continuous (harmonicSignedCoord χ hχ) :=
    (continuous_const.mul continuous_subtype_val).subtype_mk _
  have hm' : AEMeasurable (harmonicSignedCoord χ hχ ∘ y) (L.pl.restrict S) :=
    hsc.measurable.comp_aemeasurable hmy
  let g : Set.Icc (-2:ℝ) 2 → ℝ := fun t => (p.eval t.val)^2 / M
  have hg : Continuous g := ((p.continuous.comp continuous_subtype_val).pow 2).div_const M
  have hgi : Integrable g (harmonicModel (Ideal.absNorm w.maximalIdeal.asIdeal)) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hci : Integrable (g ∘ (harmonicSignedCoord χ hχ ∘ y)) (L.pl.restrict S) := by
    rw [← hmap] at hgi
    exact (integrable_map_measure hg.aestronglyMeasurable hm').mp hgi
  have e1 : (∫ t : Set.Icc (-2:ℝ) 2, (p.eval t.val)^2
      ∂harmonicModel (Ideal.absNorm w.maximalIdeal.asIdeal)) / M =
      ∫ σ, (g ∘ (harmonicSignedCoord χ hχ ∘ y)) σ ∂L.pl.restrict S := by
    rw [← integral_div]
    change (∫ t, g t ∂harmonicModel (Ideal.absNorm w.maximalIdeal.asIdeal)) = _
    conv_lhs => rw [← hmap]
    exact integral_map hm' hg.aestronglyMeasurable
  have hi := (spectral_real L.D L.h L.pl L.H.unit L.hp B).1
  have e2 : (∫ σ, B.A σ ∂L.pl) = ∫ σ, B.A σ ∂L.pl.restrict S :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun σ hσ => off σ hσ).symm
  constructor
  · rw [e1,e2,← integral_sub hi.restrict hci,← Real.norm_eq_abs]
    have hb := norm_integral_le_of_norm_le_const (μ:=L.pl.restrict S) (C:=δ)
      (f:=fun σ => B.A σ - (g ∘ (harmonicSignedCoord χ hχ ∘ y)) σ) (by
        filter_upwards [ae_restrict_mem₀ hS] with σ hσ
        have ev : ((harmonicSignedCoord χ hχ ∘ y) σ).val = χ *
            ((Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal) +
              (Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal))⁻¹) * D.x σ) := by
          simp only [Function.comp_apply,harmonicSignedCoord]
          rw [hy σ hσ]
        rw [Real.norm_eq_abs]
        simp only [g,Function.comp_apply] at ev ⊢
        rw [ev]
        exact near σ hσ)
    simpa [Measure.real] using hb
  · apply integral_congr_ae
    refine Eventually.of_forall fun σ => ?_
    by_cases hσ : (D.label σ).1 = 0
    · simp only [hsign σ hσ,mul_one]
    · simp only [off σ hσ,zero_mul]

/-- The convolution tests of F387 for a fixed polynomial: their Plancherel
means, with and without the sign, tend to the normalized model integral
at the geometric rate satakeRadius(q)^(2m). -/
theorem harmonic_polynomial_mean (hc : BallConductor (F:=F) w τ d)
    (mass : L.D.μ (D.family.levels 0) = 1)
    (kl : ∀ r σ, ∀ v ∈ invariantSpace L.D (D.family.levels 0) σ,
      (∫ g, harmonicShell w L r g • L.D.ρ σ g v ∂L.D.μ) =
        (U r ((Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal) +
          (Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal))⁻¹) * D.x σ):ℂ) • v)
    (χ : ℝ) (hχ : |χ| = 1) (p : ℝ[X]) (M : ℝ) (hp : 0 < M)
    (bound : ∀ t : ℝ, |t| ≤ 2 → p.eval t ^ 2 ≤ M) :
    ∃ B : ℕ → SpectralTest L.D L.h,
    (∀ m σ, (0 ≤ (B m).A σ ∧ (B m).A σ ≤ 1) ∧
      |(B m).A σ - (if (D.label σ).1 = 0 then
        (p.eval (χ * ((Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal) +
          (Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal))⁻¹) * D.x σ)))^2 / M else 0)| ≤
        satakeRadius (Ideal.absNorm w.maximalIdeal.asIdeal) ^ (2*(m+1))) ∧
    (∀ m, |(∫ σ, (B m).A σ ∂L.pl) - (∫ t : Set.Icc (-2:ℝ) 2, (p.eval t.val)^2
        ∂harmonicModel (Ideal.absNorm w.maximalIdeal.asIdeal)) / M| ≤
        satakeRadius (Ideal.absNorm w.maximalIdeal.asIdeal) ^ (2*(m+1))) ∧
    Tendsto (fun m => ∫ σ, (B m).A σ ∂L.pl) atTop
      (𝓝 ((∫ t : Set.Icc (-2:ℝ) 2, (p.eval t.val)^2
        ∂harmonicModel (Ideal.absNorm w.maximalIdeal.asIdeal)) / M)) ∧
    Tendsto (fun m => ∫ σ, (B m).A σ * labelSign (D.label σ).2 ∂L.pl) atTop
      (𝓝 ((∫ t : Set.Icc (-2:ℝ) 2, (p.eval t.val)^2
        ∂harmonicModel (Ideal.absNorm w.maximalIdeal.asIdeal)) / M)) := by
  choose B hB using fun m : ℕ =>
    harmonic_polynomial_test w L D hc χ hχ p M hp bound (m+1) (Nat.succ_pos m)
  have hq : (1:ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  obtain ⟨hr,hr'⟩ := satake_radius hq
  have off (m σ) (hσ : (D.label σ).1 ≠ 0) : (B m).A σ = 0 := by
    rw [(hB m σ).1,if_neg hσ]
  have near (m σ) (hσ : (D.label σ).1 = 0) := by
    have h := (hB m σ).2.2.2
    rw [if_pos hσ] at h
    exact h
  have me (m) := harmonic_polynomial_mean_error w L D mass kl χ hχ p M
    (satakeRadius (Ideal.absNorm w.maximalIdeal.asIdeal) ^ (2*(m+1))) (B m) (off m) (near m)
  have hz : Tendsto (fun m : ℕ =>
      satakeRadius (Ideal.absNorm w.maximalIdeal.asIdeal) ^ (2*(m+1))) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').comp
      (tendsto_atTop_mono (fun m => (by omega : m ≤ 2*(m+1))) tendsto_id)
  have lim : Tendsto (fun m => ∫ σ, (B m).A σ ∂L.pl) atTop
      (𝓝 ((∫ t : Set.Icc (-2:ℝ) 2, (p.eval t.val)^2
        ∂harmonicModel (Ideal.absNorm w.maximalIdeal.asIdeal)) / M)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun m => by rw [Real.norm_eq_abs]; exact (me m).1) hz
  refine ⟨B,fun m σ => ⟨(hB m σ).2.1,(hB m σ).2.2.2⟩,fun m => (me m).1,lim,?_⟩
  simpa only [(me _).2] using lim

end QuadraticTwists.Hilbert.Hecke
