import HilbertHarmonicPolarPatch

/-! §24, v1 line 5516. The disk radius and the projective rotation
are sampled together. The law is independent of the Haar scale and
the weight. The scale appears only in the compact profile. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Real Set Filter
open scoped Classical
set_option maxHeartbeats 1200000

def harmonicPolarTent (p : ℝ × ℝ) : ℝ :=
  max 0 (1/4 - |p.1 - 1/2| - |p.2|)

def harmonicPolarMass : ℝ :=
  ∫ p : ℝ × ℝ, p.1 * harmonicPolarTent p

def harmonicPolarProfile (C : ℝ) (p : ℝ × ℝ) : ℝ :=
  harmonicPolarTent p / (2 * π * C * harmonicPolarMass)

def harmonicPolarLaw : Measure (ℝ × ℝ) :=
  volume.withDensity fun p : ℝ × ℝ => ENNReal.ofReal (p.1 * harmonicPolarTent p / harmonicPolarMass)

theorem harmonic_polar_tent_support (p : ℝ × ℝ) (h : harmonicPolarTent p ≠ 0) :
    1/4 ≤ p.1 ∧ p.1 ≤ 3/4 ∧ |p.2| ≤ 1/4 := by
  have ht : 0 < 1/4 - |p.1 - 1/2| - |p.2| :=
    lt_of_not_ge fun hn => h (max_eq_left hn)
  obtain ⟨hl,hu⟩ := abs_le.mp (show |p.1 - 1/2| ≤ 1/4 by linarith [abs_nonneg p.2])
  exact ⟨by linarith,by linarith,by linarith [abs_nonneg (p.1 - 1/2)]⟩

theorem harmonic_polar_tent :
    Continuous harmonicPolarTent ∧
    Integrable (fun p : ℝ × ℝ => p.1 * harmonicPolarTent p) ∧
    (∀ p : ℝ × ℝ, 0 ≤ p.1 * harmonicPolarTent p) ∧ 0 < harmonicPolarMass := by
  have ht : Continuous harmonicPolarTent := by unfold harmonicPolarTent; fun_prop
  have hc := continuous_fst.mul ht
  have hk : HasCompactSupport (fun p : ℝ × ℝ => p.1 * harmonicPolarTent p) := by
    apply HasCompactSupport.intro ((isCompact_Icc (a := (1/4:ℝ)) (b := 3/4)).prod
      (isCompact_Icc (a := -(1/4:ℝ)) (b := 1/4)))
    intro p hp
    have hz : harmonicPolarTent p = 0 := by
      by_contra h
      obtain ⟨l,u,b⟩ := harmonic_polar_tent_support p h
      exact hp ⟨⟨l,u⟩,abs_le.mp b⟩
    exact mul_eq_zero_of_right _ hz
  have hi := hc.integrable_of_hasCompactSupport (μ := volume) hk
  have hn (p : ℝ × ℝ) : 0 ≤ p.1 * harmonicPolarTent p := by
    by_cases h : harmonicPolarTent p = 0
    · simp [h]
    exact mul_nonneg (le_trans (by norm_num) (harmonic_polar_tent_support p h).1) (le_max_left _ _)
  refine ⟨ht,hi,hn,integral_pos_of_integrable_nonneg_nonzero
    (x := ((1/2:ℝ),0)) hc hi hn ?_⟩
  norm_num [harmonicPolarTent]

theorem harmonic_polar_probability :
    IsProbabilityMeasure harmonicPolarLaw ∧
    (∀ᵐ p ∂harmonicPolarLaw, 0 < p.1 ∧ p.1 < 1 ∧ |p.2| < π/2) := by
  obtain ⟨ht,hi,hn,hm⟩ := harmonic_polar_tent
  have hd := hi.div_const harmonicPolarMass
  have hnn (p : ℝ × ℝ) := div_nonneg (hn p) hm.le
  unfold harmonicPolarLaw
  constructor
  · constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hd (Eventually.of_forall hnn),integral_div]
    change ENNReal.ofReal (harmonicPolarMass / harmonicPolarMass) = 1
    rw [div_self hm.ne',ENNReal.ofReal_one]
  · have hmeas := ((continuous_fst.mul ht).div_const harmonicPolarMass).measurable.ennreal_ofReal
    apply (ae_withDensity_iff hmeas).mpr
    refine Eventually.of_forall fun p hp => ?_
    have h : harmonicPolarTent p ≠ 0 := fun hz => hp (by simp [hz])
    obtain ⟨l,u,b⟩ := harmonic_polar_tent_support p h
    exact ⟨by linarith,by linarith,by linarith [Real.pi_gt_three]⟩

theorem harmonic_polar_density (C : ℝ) (hC : 0 < C) (p : ℝ × ℝ) :
    p.1 * harmonicPolarTent p / harmonicPolarMass =
      2 * π * (C * p.1 * harmonicPolarProfile C p) := by
  have hm := harmonic_polar_tent.2.2.2
  have hp := Real.pi_pos
  unfold harmonicPolarProfile
  field_simp
  ring

theorem harmonic_polar_profile_support (C : ℝ) :
    HasCompactSupport (harmonicPolarProfile C) ∧
    tsupport (harmonicPolarProfile C) ⊆ Ioo (0:ℝ) 1 ×ˢ Ioo (-(π/2)) (π/2) := by
  let K := Icc (1/4:ℝ) (3/4) ×ˢ Icc (-(1/4:ℝ)) (1/4)
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hs : Function.support (harmonicPolarProfile C) ⊆ K := by
    intro p hp
    have ht : harmonicPolarTent p ≠ 0 :=
      fun hz => hp (by simp only [harmonicPolarProfile,hz,zero_div])
    obtain ⟨l,u,b⟩ := harmonic_polar_tent_support p ht
    exact ⟨⟨l,u⟩,abs_le.mp b⟩
  refine ⟨HasCompactSupport.of_support_subset_isCompact hk hs,
    (closure_minimal hs hk.isClosed).trans ?_⟩
  rintro p ⟨⟨l,u⟩,⟨a,b⟩⟩
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith [Real.pi_gt_three],
    by linarith [Real.pi_gt_three]⟩⟩

theorem harmonic_polar_law_density (C : ℝ) (hC : 0 < C) :
    harmonicPolarLaw = volume.withDensity (fun p : ℝ × ℝ =>
      ENNReal.ofReal (2 * π * (C * p.1 * harmonicPolarProfile C p))) := by
  simp only [harmonicPolarLaw,harmonic_polar_density C hC]

theorem harmonic_polar_bump (C : ℝ) (hC : 0 < C) (Y : Type)
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] :
    ∃ (d : ℝ × ℝ → ℝ) (P : Measure (ℝ × ℝ)), Continuous d ∧ (∀ p, 0 ≤ d p) ∧
      (∀ r β, d (r,β) ≠ 0 → 1/4 ≤ r ∧ r ≤ 3/4 ∧ |β| ≤ 1/4) ∧
      IsProbabilityMeasure P ∧ (∀ᵐ p ∂P, 0 < p.1 ∧ p.1 < 1) ∧
      ∀ f : ℝ × ℝ → Y, (∫ p, ((C * p.1 * d p : ℝ) : ℂ) • f p) =
        ∫ p, (2 * Real.pi : ℂ)⁻¹ • f p ∂P := by
  obtain ⟨ht,_,hn,hm⟩ := harmonic_polar_tent
  obtain ⟨prob,sub⟩ := harmonic_polar_probability
  refine ⟨harmonicPolarProfile C,harmonicPolarLaw,ht.div_const _,?_,?_,prob,
    sub.mono (fun _ h => ⟨h.1,h.2.1⟩),?_⟩
  · intro p
    exact div_nonneg (le_max_left _ _) (by positivity)
  · intro r β h
    exact harmonic_polar_tent_support (r,β)
      (fun hz => h (by simp only [harmonicPolarProfile,hz,zero_div]))
  intro f
  have hmeas := ((continuous_fst.mul ht).div_const harmonicPolarMass).measurable.ennreal_ofReal
  unfold harmonicPolarLaw
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  dsimp only
  have hp : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  rw [ENNReal.toReal_ofReal (div_nonneg (hn p) hm.le),← Complex.coe_smul,smul_smul,
    harmonic_polar_density C hC,Complex.ofReal_mul (2 * π),Complex.ofReal_mul 2,
    Complex.ofReal_ofNat,
    mul_comm _ ((2 * Real.pi : ℂ)⁻¹),← mul_assoc,inv_mul_cancel₀ hp,one_mul]

end QuadraticTwists.Hilbert.Hecke
