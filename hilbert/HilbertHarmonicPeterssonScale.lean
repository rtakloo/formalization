import HilbertHarmonicPeterssonCoverage

/-! §22, 5093–5097. Petersson normalization and square-integrability tests. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Filter
open scoped Classical ENNReal ComplexConjugate
set_option maxHeartbeats 2400000
local notation "Forms" => ({z : ℂ // 0 < Complex.im z} → ℂ)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ
local notation "extU" => harmonicUpperExtension

theorem harmonic_petersson_kernel_scale (n : ℕ) (μ : Measure ℂ) (c : ℝ≥0∞)
    (hc : c ≠ 0) (fin : c ≠ ∞) (g : ℂ → ℂ) :
    harmonicPeterssonKernel n (c • μ) g = harmonicPeterssonKernel n μ g := by
  ext f
  let F := harmonicPetersson (n+1) (extU f) g
  change (Integrable F (c • μ) ∧ (∫ z, F z ∂(c • μ)) = 0) ↔
    (Integrable F μ ∧ (∫ z, F z ∂μ) = 0)
  rw [integrable_smul_measure hc fin, integral_smul_measure,smul_eq_zero,
    or_iff_right (ENNReal.toReal_pos hc fin).ne']

theorem harmonic_petersson_new_scale (N n : ℕ) (μ : Measure ℂ) (c : ℝ≥0∞)
    (hc : c ≠ 0) (fin : c ≠ ∞) :
    harmonicPeterssonNew N n (c • μ) = harmonicPeterssonNew N n μ := by
  simp only [harmonicPeterssonNew,harmonic_petersson_kernel_scale n μ c hc fin]

variable (Γ : Type) [Group Γ] [Countable Γ] [MeasurableSpace Γ]
    [MulAction Γ ℂ] [MeasurableSMul Γ ℂ] (μ : Measure ℂ) [SMulInvariantMeasure Γ ℂ μ]

theorem harmonic_petersson_intrinsic_scale (N n : ℕ) (eff : harmonicEffectiveLevel Γ N)
    (c : ℝ≥0∞) (hc : c ≠ 0) (fin : c ≠ ∞) (S T : Set ℂ)
    (hs : IsFundamentalDomain Γ S μ) (ht : IsFundamentalDomain Γ T (c • μ)) :
    let U := harmonicPeterssonNew N n (μ.restrict S)
    let V := harmonicPeterssonNew N n ((c • μ).restrict T)
    U = V ∧ ∀ (P : (↥N.primeFactors → ℤˣ) → Prop) (D : ℤ) (h : ℝ),
      harmonicSignedClassical N n U P = harmonicSignedClassical N n V P ∧
      harmonicClassicalEvent N n D h U P = harmonicClassicalEvent N n D h V P := by
  intro U V
  have eq : U = V := by
    unfold U V
    rw [Measure.restrict_smul,harmonic_petersson_new_scale N n _ c hc fin]
    exact harmonic_petersson_new_domain Γ μ N n eff S T hs
      (ht.mono (Measure.absolutelyContinuous_smul hc))
  rw [eq]
  exact ⟨rfl,fun _ _ _ => ⟨rfl,rfl⟩⟩

theorem harmonic_petersson_mixed (n : ℕ) (ν : Measure ℂ) (f g : ℂ → ℂ)
    (mf : Measurable f) (mg : Measurable g)
    (hf : Integrable (harmonicPetersson n f f) ν)
    (hg : Integrable (harmonicPetersson n g g) ν) :
    Integrable (harmonicPetersson n f g) ν := by
  apply (hf.norm.add hg.norm).mono'
  · apply Measurable.aestronglyMeasurable
    unfold harmonicPetersson
    exact (((Complex.continuous_ofReal.comp Complex.continuous_im).pow _).measurable.mul mf).mul (Complex.continuous_conj.measurable.comp mg)
  filter_upwards with z
  simp only [Pi.add_apply,harmonicPetersson,norm_mul,Complex.norm_conj]
  rw [mul_assoc,mul_assoc,mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  nlinarith [sq_nonneg (‖f z‖ - ‖g z‖),mul_nonneg (norm_nonneg (f z)) (norm_nonneg (g z))]

theorem harmonic_petersson_dilate_square (p m n : ℕ) (hp : p.Prime) (b d : ℤ)
    (bez : (p:ℤ)*d-(m:ℤ)*b = 1) (g : ℂ → ℂ) (hg : harmonicLowerLaw m n g)
    (z : ℂ) (hz : 0 < z.im) :
    harmonicPetersson n g g (harmonicAtkinPoint p m b d z) =
      (p:ℂ)^(2*(n+1)) * harmonicPetersson n (fun z => g (p*z)) (fun z => g (p*z)) z := by
  let B : Mat := !![(1:ℤ),b;m,(p:ℤ)*d]
  have det : B.det = 1 := by simpa [B,Matrix.det_fin_two,mul_comm b] using bez
  have pos : 0 < ((p:ℂ)*z).im := by
    simp only [Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero]
    exact mul_pos (by exact_mod_cast hp.pos) hz
  have law := hg B det (dvd_refl _) _ pos
  have ne : (B 1 0:ℂ)*(p*z)+B 1 1 ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    have hr := congrArg Complex.re h
    simp only [Complex.add_im,Complex.mul_im (B 1 0:ℂ),Complex.intCast_im,
      Complex.intCast_re,zero_mul,add_zero] at hi
    have h0 : B 1 0 = 0 := by exact_mod_cast (mul_eq_zero.mp hi).resolve_right pos.ne'
    simp [h0] at hr
    simp [Matrix.det_fin_two,h0,hr] at det
  have eq : harmonicAtkinPoint p m b d z = harmonicMobius B (p*z) := by
    simp [harmonicAtkinPoint,harmonicMobius,B,mul_left_comm,mul_assoc]
  rw [eq,harmonic_petersson_change n B det _ g g law,law,
    mul_div_cancel_left₀ _ (pow_ne_zero _ ne)]
  simp [harmonicPetersson,mul_pow,mul_assoc]

theorem harmonic_cusp_measurable {N n : ℕ} {f : Forms} (hf : f ∈ harmonicCuspSubspace N n) :
    Measurable (extU f) := by
  let A := {z : ℂ | 0 < z.im}
  have ha : MeasurableSet A := (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  have he : extU f = A.piecewise (extU f) 0 := by
    funext z
    by_cases h : 0 < z.im <;> simp [Set.piecewise,A,h,harmonicUpperExtension]
  rw [he]
  exact ContinuousOn.measurable_piecewise hf.1.continuousOn continuous_zero.continuousOn ha

theorem harmonic_petersson_integrable (p m n : ℕ) (hp : p.Prime)
    (eff : harmonicEffectiveLevel Γ (p*m)) (tiles : harmonicPrimeTiling Γ μ p m)
    (S : Set ℂ) (hs : IsFundamentalDomain Γ S μ)
    (f g : Forms) (hf : f ∈ harmonicCuspSubspace (p*m) n) (hg : g ∈ harmonicCuspSubspace m n)
    (sq : ∀ U, IsFundamentalDomain Γ U μ →
      IntegrableOn (harmonicPetersson (n+1) (extU f) (extU f)) U μ ∧
      IntegrableOn (harmonicPetersson (n+1) (extU g) (extU g)) U μ) :
    IntegrableOn (harmonicPetersson (n+1) (extU f) (extU g)) S μ ∧
    IntegrableOn (harmonicPetersson (n+1) (extU f) (fun z => extU g (p*z))) S μ := by
  have mf := harmonic_cusp_measurable hf
  have mg := harmonic_cusp_measurable hg
  refine ⟨harmonic_petersson_mixed _ _ _ _ mf mg (sq S hs).1 (sq S hs).2,?_⟩
  obtain ⟨b,d,U,T,_,bez,hu,ht,_,pos,_,move⟩ := tiles
  let W := harmonicAtkinPoint p m b d
  let G := fun z : ℂ => extU g (p*z)
  let A := harmonicPetersson (n+1) (extU g) (extU g)
  have meas : Measurable W := by unfold W harmonicAtkinPoint; fun_prop
  have hi : Integrable A ((μ.restrict U).map W) := by
    rw [show (μ.restrict U).map W = μ.restrict T from move]
    exact (sq T ht).2
  let c := (p:ℂ)^(2*(n+1+1))
  have hc : c ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have raised : Integrable (harmonicPetersson (n+1) G G) (μ.restrict U) := by
    apply ((hi.comp_measurable meas).const_mul c⁻¹).congr
    filter_upwards [pos] with z hz
    change c⁻¹ * A (W z) = _
    rw [show A (W z) = c * harmonicPetersson (n+1) G G z from
      harmonic_petersson_dilate_square p m _ hp b d bez _ hg.2.1 z hz,inv_mul_cancel_left₀ hc]
  apply (harmonic_old_domains Γ μ p m (n+1) hp eff U S hu hs _ _ hf.2.1 hg.2.1
    G (Or.inr rfl)).1.mp
  exact harmonic_petersson_mixed _ _ _ _ mf (mg.comp (measurable_const.mul measurable_id))
    (sq U hu).1 raised

end QuadraticTwists.Hilbert.Hecke
