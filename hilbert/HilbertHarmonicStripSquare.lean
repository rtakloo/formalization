import HilbertHarmonicOwnLevelSquare
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! §22, 5093–5097. Petersson integrability on finite covers by cusp strips. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Filter Set
open scoped Classical ENNReal ComplexConjugate
attribute [local instance] harmonicGammaMeas harmonic_gamma_countable harmonic_gamma_singleton
  harmonic_gamma_action
set_option maxHeartbeats 2500000
local notation "Forms" => ({z : ℂ // 0 < Complex.im z} → ℂ)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ
local notation "extU" => harmonicUpperExtension
set_option quotPrecheck false
local notation "area" => ((volume : Measure ℂ).withDensity
  (fun z => ENNReal.ofReal ((Complex.im z ^ 2)⁻¹))).restrict {z : ℂ | 0 < Complex.im z}

def harmonicHeightStrip (a b : ℝ) :=
  Complex.measurableEquivRealProd ⁻¹' (Icc (-b) b ×ˢ Ioi a)

theorem harmonic_strip_area (a b : ℝ) (ha : 0 < a) :
    area (harmonicHeightStrip a b) < ∞ := by
  have hx : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc (-b) b) :=
    integrableOn_const.mpr (Or.inr isCompact_Icc.measure_lt_top)
  have hy := integrableOn_Ioi_rpow_of_lt (a := (-2:ℝ)) (by norm_num) ha
  have hxy := Integrable.mul_prod hx hy
  rw [Measure.prod_restrict,← Measure.volume_eq_prod] at hxy
  have H : IntegrableOn (fun z : ℂ => (z.im^2)⁻¹) (harmonicHeightStrip a b) := by
    have h := (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
      Complex.measurableEquivRealProd.measurableEmbedding).mpr hxy
    apply h.congr_fun _ (measurableSet_Icc.prod measurableSet_Ioi |>.preimage
      Complex.measurableEquivRealProd.measurable)
    intro z hz
    change 1 * z.im ^ (-2:ℝ) = _
    rw [one_mul,Real.rpow_neg (le_trans ha.le (le_of_lt (show a < z.im from hz.2))),
      Real.rpow_two]
  refine lt_of_le_of_lt (Measure.restrict_le_self _) ?_
  rw [withDensity_apply']
  exact (lintegral_ofReal_le_lintegral_enorm _).trans_lt H.2

theorem harmonic_strip_bound (k : ℕ) (y t C F : ℝ) (hy : 0 < y) (ht : 0 < t)
    (hf : 0 ≤ F) (decay : F ≤ C * Real.exp (-(t*y))) :
    y^(2*k) * F * F ≤ ((k.factorial:ℝ)*C / t^k)^2 := by
  have le : y^k * F ≤ (k.factorial:ℝ)*C / t^k := by
    rw [le_div_iff₀ (pow_pos ht k)]
    have fac := (div_le_iff₀ (show (0:ℝ) < k.factorial by positivity)).mp
      (Real.pow_div_factorial_le_exp _ (mul_pos ht hy).le k)
    calc
      _ = (t*y)^k * F := by rw [mul_pow]; ring
      _ ≤ (Real.exp (t*y)*k.factorial) * F := mul_le_mul_of_nonneg_right fac hf
      _ ≤ (Real.exp (t*y)*k.factorial) * (C * Real.exp (-(t*y))) :=
        mul_le_mul_of_nonneg_left decay (by positivity)
      _ = _ := by rw [Real.exp_neg]; field_simp; ring
  rw [mul_comm 2 k,pow_mul,show (y^k)^2*F*F = (y^k*F)^2 by ring]
  exact pow_le_pow_left₀ (by positivity) le _

theorem harmonic_strip_norm (k : ℕ) (A : Mat) (det : A.det = 1) (f : ℂ → ℂ)
    (z : ℂ) (hz : 0 < z.im) :
    let u := f (harmonicMobius A z) / ((A 1 0:ℂ)*z + A 1 1)^(2*(k+1))
    ‖harmonicPetersson k f f (harmonicGammaMap A z)‖ =
      z.im^(2*(k+1)) * ‖u‖ * ‖u‖ := by
  intro u
  let J := (A 1 0:ℂ)*z+A 1 1
  obtain ⟨ne,pos⟩ := harmonic_gamma_upper A det z hz
  have hd : (A 0 0:ℝ)*A 1 1 - A 0 1*(A 1 0:ℝ) = 1 := by
    rw [Matrix.det_fin_two] at det
    exact_mod_cast det
  have im : (harmonicMobius A z).im = z.im / ‖J‖^2 := by
    rw [harmonicMobius,Complex.div_im,← sub_div,Complex.normSq_eq_norm_sq]
    congr 1
    simp
    linear_combination z.im * hd
  rw [harmonicGammaMap,if_pos hz,harmonicPetersson]
  simp only [u,norm_mul,norm_pow,Complex.norm_real,Complex.norm_conj,norm_div,
    Real.norm_eq_abs,abs_of_pos pos]
  simp only [im,div_pow,← pow_mul,J]
  ring

def harmonicStripDecay (a b : ℝ) (n : ℕ) (f : Forms) (A : Mat) : Prop :=
  ∃ t C : ℝ, 0 < t ∧ ∀ z ∈ harmonicHeightStrip a b,
    ‖extU f (harmonicMobius A z) / ((A 1 0:ℂ)*z+A 1 1)^(2*(n+2))‖ ≤
      C * Real.exp (-(t*z.im))

theorem harmonic_strip_integrable (μ : Measure ℂ) [SMulInvariantMeasure (harmonicGamma 1) ℂ μ]
    (vol : μ = area) (a b : ℝ) (ha : 0 < a) (N n : ℕ) (f : Forms)
    (hf : f ∈ harmonicCuspSubspace N n) (A : Mat) (det : A.det = 1)
    (decay : harmonicStripDecay a b n f A) :
    IntegrableOn (harmonicPetersson (n+1) (extU f) (extU f))
      (harmonicGammaMap A '' harmonicHeightStrip a b) μ := by
  let γ : harmonicGamma 1 := ⟨harmonicGammaPerm A det,A,det,by simp,fun _ => rfl⟩
  let F := harmonicPetersson (n+1) (extU f) (extU f)
  have meas : Measurable F := by
    have mg := harmonic_cusp_measurable hf
    exact (((Complex.continuous_ofReal.comp Complex.continuous_im).pow _).measurable.mul mg).mul
      (Complex.continuous_conj.measurable.comp mg)
  change IntegrableOn F ((fun z : ℂ => γ • z) '' harmonicHeightStrip a b) μ
  rw [(measurePreserving_smul γ μ).integrableOn_image (measurableEmbedding_const_smul _)]
  obtain ⟨t,C,ht,decay⟩ := decay
  have bound : IntegrableOn (fun _ : ℂ => (((n+2).factorial:ℝ)*C/t^(n+2))^2)
      (harmonicHeightStrip a b) μ := integrableOn_const.mpr
    (Or.inr (by rw [vol]; exact harmonic_strip_area a b ha))
  apply Integrable.mono' bound (meas.comp (measurable_const_smul γ)).aestronglyMeasurable
  have hstrip : MeasurableSet (harmonicHeightStrip a b) :=
    (measurableSet_Icc.prod measurableSet_Ioi).preimage Complex.measurableEquivRealProd.measurable
  filter_upwards [ae_restrict_mem hstrip] with z hz
  have pos := ha.trans (show a < z.im from hz.2)
  change ‖harmonicPetersson (n+1) (extU f) (extU f) (harmonicGammaMap A z)‖ ≤ _
  rw [harmonic_strip_norm (n+1) A det _ z pos]
  exact harmonic_strip_bound _ _ _ _ _ pos ht (norm_nonneg _) (decay z hz)

def harmonicStripCover (μ : Measure ℂ) (N n : ℕ) (f : Forms) : Prop :=
  ∃ (a b : ℝ) (s : Set ℂ) (T : Finset Mat), 0 < a ∧
    IsFundamentalDomain (harmonicGamma N) s μ ∧
    s ⊆ ⋃ A ∈ T, harmonicGammaMap A '' harmonicHeightStrip a b ∧
    ∀ A ∈ T, A.det = 1 ∧ harmonicStripDecay a b n f A

theorem harmonic_strip_own_square (μ : Measure ℂ) [SMulInvariantMeasure (harmonicGamma 1) ℂ μ]
    (vol : μ = area) (N n : ℕ) (f : Forms) (hf : f ∈ harmonicCuspSubspace N n)
    (cover : harmonicStripCover μ N n f) : harmonicOwnSquare μ N n f := by
  obtain ⟨a,b,s,T,ha,hs,sub,good⟩ := cover
  refine ⟨s,hs,IntegrableOn.mono_set ?_ sub⟩
  apply integrableOn_finset_iUnion.mpr
  intro A hA
  exact harmonic_strip_integrable μ vol a b ha N n f hf A (good A hA).1 (good A hA).2

theorem harmonic_strip_mixed (N : ℕ) (μ : Measure ℂ)
    [SMulInvariantMeasure (harmonicGamma 1) ℂ μ]
    [SMulInvariantMeasure (harmonicGamma N) ℂ μ]
    (inv : ∀ p : ℕ, p.Prime → p ∣ N → SMulInvariantMeasure (harmonicGamma (N/p)) ℂ μ)
    (vol : μ = area)
    (tiles : ∀ p : ℕ, p.Prime → p ∣ N → harmonicPrimeTiling (harmonicGamma N) μ p (N/p))
    (S : Set ℂ) (hs : IsFundamentalDomain (harmonicGamma N) S μ)
    (covers : ∀ L : ℕ, L ∣ N → ∀ n f, f ∈ harmonicCuspSubspace L n → harmonicStripCover μ L n f) :
    ∀ n f a, harmonicNormalizedCusp N (2*(n+2)) f a →
      ∀ p : ℕ, p.Prime → p ∣ N → ∀ g : harmonicCuspSubspace (N/p) n,
        IntegrableOn (harmonicPetersson (n+1) (extU f) (extU g.val)) S μ ∧
        IntegrableOn (harmonicPetersson (n+1) (extU f) (fun z => extU g.val (p*z))) S μ := by
  have pos : ∀ᵐ z ∂μ, 0 < z.im := by
    rw [vol]
    exact ae_restrict_mem (measurableSet_lt measurable_const Complex.measurable_im)
  intro n f a cusp p hp dv g
  have hf := harmonic_normalized_subspace cusp
  have high := harmonic_strip_own_square μ vol N n f hf (covers N (dvd_refl _) n f hf)
  have low := harmonic_strip_own_square μ vol (N/p) n g.val g.property
    (covers _ (Nat.div_dvd_of_dvd dv) n _ g.property)
  let m := N/p
  have prod : p*m = N := Nat.mul_div_cancel' dv
  letI : SMulInvariantMeasure (harmonicGamma m) ℂ μ := inv p hp dv
  letI : SMulInvariantMeasure (harmonicGamma (p*m)) ℂ μ := by rw [prod]; infer_instance
  refine harmonic_own_level_integrable p m n hp μ pos ?_ S ?_ f g.val ?_ g.property ?_ low
  · rw [prod]; exact tiles p hp dv
  · rw [prod]; exact hs
  · rw [prod]; exact hf
  · rw [prod]; exact high

end QuadraticTwists.Hilbert.Hecke
