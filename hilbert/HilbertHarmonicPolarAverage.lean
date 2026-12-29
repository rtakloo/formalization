import HilbertHarmonicPolarIntegrable
import HilbertHarmonicPolarHaar
import HilbertHarmonicPolarPeriod
import HilbertHarmonicPolarAction

/-! §24, v1 lines 5514–5515. Forward and inverse orbit averages on
the real patch. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Set Real
open scoped Classical
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
set_option maxHeartbeats 1600000
local notation "J" => Ioo (-(π/2)) (π/2)
local notation "R" => (fun θ => realClass (klRotation θ))
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
theorem harmonic_chart_integrable (f : RealPGL → X) (hf : Continuous f)
    (hk : HasCompactSupport f) (hs : tsupport f ⊆ harmonicPatchTarget)
    (w : ℂ → ℝ) (hw : ContinuousOn w harmonicUpper) :
    IntegrableOn (fun p : ℂ × ℝ => w p.1 • f (harmonicPatchMap p)) harmonicPatch := by
  let K := harmonicPatchInv '' tsupport f
  have hc : IsCompact K := IsCompact.image_of_continuousOn hk (harmonic_patch_inv_cont.mono hs)
  have hu : K ⊆ harmonicPatch := by
    rintro _ ⟨g,hg,rfl⟩
    exact (harmonic_patch_back (hs hg)).1
  have he : ContinuousOn (fun p : ℂ × ℝ => w p.1 • f (harmonicPatchMap p)) harmonicPatch :=
    (hw.comp continuous_fst.continuousOn (fun _ h => h.1)).smul
      (hf.comp_continuousOn harmonic_patch_cont)
  have hi := (he.mono hu).integrableOn_compact (μ:=volume) hc
  apply IntegrableOn.congr_fun
    (((integrable_indicator_iff hc.measurableSet).mpr hi).integrableOn)
    _ harmonicPatchHomeomorph.open_source.measurableSet
  intro p hp
  by_cases h : p ∈ K
  · exact indicator_of_mem h _
  rw [indicator_of_not_mem h]
  have hz : f (harmonicPatchMap p) = 0 := by
    by_contra hn
    exact h ⟨_,subset_tsupport f hn,harmonic_patch_left hp⟩
  simp [hz]

theorem harmonic_weight_cont :
    ContinuousOn (fun t : ℂ => (1+t.im)⁻¹) harmonicUpper :=
  (continuous_const.add Complex.continuous_im).continuousOn.inv₀
    (fun t ht => (show 0 < 1+t.im from ht).ne')

omit [CompleteSpace X] in
theorem harmonic_moving_average (f : RealPGL → X) (hf : Continuous f)
    (hk : HasCompactSupport f) (hs : tsupport f ⊆ harmonicPatchTarget)
    (w : ℂ → ℝ) (hw : ContinuousOn w harmonicUpper) (c : ℝ)
    (T : ℂ → ℂ) (U : ℂ × ℝ → RealPGL)
    (hc : ContinuousOn U (harmonicUpper ×ˢ univ))
    (he : ∀ t ∈ harmonicUpper, (∫ θ in J, f (U (t,θ))) =
      ∫ θ in J, f (harmonicPatchMap (T t,θ)))
    (hn : ∀ t ∈ harmonicUpper, (∫ θ in J, ‖f (U (t,θ))‖) =
      ∫ θ in J, ‖f (harmonicPatchMap (T t,θ))‖)
    (hi : ∀ v : ℂ → ℝ, IntegrableOn (fun t => w t • v t) harmonicUpper →
      IntegrableOn (fun t => (1+t.im)⁻¹ • v (T t)) harmonicUpper)
    (heq : ∀ v : ℂ → X, (∫ t in harmonicUpper, (1+t.im)⁻¹ • v (T t)) =
      c • ∫ t in harmonicUpper, w t • v t) :
    IntegrableOn (fun p : ℂ × ℝ => (1+p.1.im)⁻¹ • f (U p)) harmonicPatch ∧
    (∫ p in harmonicPatch, (1+p.1.im)⁻¹ • f (U p)) =
      c • ∫ p in harmonicPatch, w p.1 • f (harmonicPatchMap p) := by
  let F := fun p : ℂ × ℝ => (1+p.1.im)⁻¹ • f (U p)
  have hF : ContinuousOn F harmonicPatch :=
    (harmonic_weight_cont.comp continuous_fst.continuousOn (fun _ h => h.1)).smul
      (hf.comp_continuousOn (hc.mono (fun _ h => ⟨h.1,mem_univ _⟩)))
  have h0 := harmonic_chart_integrable (fun g => ‖f g‖) hf.norm hk.norm
    (by apply Subset.trans _ hs; apply closure_mono; intro g h he; exact h (by simp [he])) w hw
  change Integrable _ ((volume.prod volume).restrict (harmonicUpper ×ˢ J)) at h0
  rw [← Measure.prod_restrict] at h0
  have h1 := h0.integral_prod_left
  simp only [integral_smul] at h1
  have h2 := hi (fun t => ∫ θ in J, ‖f (harmonicPatchMap (t,θ))‖) h1
  have hI : IntegrableOn F harmonicPatch := by
    change Integrable F ((volume.prod volume).restrict (harmonicUpper ×ˢ J))
    rw [← Measure.prod_restrict]
    refine (integrable_prod_iff ?_).mpr ⟨?_,?_⟩
    · rw [Measure.prod_restrict]
      exact hF.aestronglyMeasurable harmonicPatchHomeomorph.open_source.measurableSet
    · filter_upwards [ae_restrict_mem harmonic_upper_meas] with t ht
      have hθ : Continuous (fun θ : ℝ => U (t,θ)) :=
        (hc.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩))
      have hfθ : Continuous (fun θ => F (t,θ)) :=
        (continuous_const (y:=(1+t.im)⁻¹)).smul (hf.comp hθ)
      exact (hfθ.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    apply Integrable.congr h2
    filter_upwards [ae_restrict_mem harmonic_upper_meas] with t ht
    have hp : 0 < 1+t.im := ht
    simp only [F,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,← smul_eq_mul,
      integral_smul,hn t ht]
  refine ⟨hI,?_⟩
  have hJ := harmonic_chart_integrable f hf hk hs w hw
  refine Eq.trans (setIntegral_prod (μ:=volume) (ν:=volume) (s:=harmonicUpper) (t:=J) F hI) ?_
  refine Eq.trans ?_ (congrArg (fun z : X => c • z)
    (setIntegral_prod (μ:=volume) (ν:=volume) (s:=harmonicUpper) (t:=J) _ hJ).symm)
  simp only [F,integral_smul]
  refine Eq.trans ?_ (heq (fun t => ∫ θ in J, f (harmonicPatchMap (t,θ))))
  apply setIntegral_congr_fun harmonic_upper_meas
  intro t ht
  simp only [he t ht]


omit [CompleteSpace X] in
theorem harmonic_forward_average (f : RealPGL → X) (hf : Continuous f)
    (hk : HasCompactSupport f) (hs : tsupport f ⊆ harmonicPatchTarget)
    {g : RealPGL} (hg : g ∈ harmonicPatchTarget) :
    IntegrableOn (fun p : ℂ × ℝ => (1+p.1.im)⁻¹ • f ((harmonicAffine p.1)⁻¹ * g * R p.2))
      harmonicPatch ∧
    (∫ p in harmonicPatch, (1+p.1.im)⁻¹ • f ((harmonicAffine p.1)⁻¹ * g * R p.2)) =
      ∫ p in harmonicPatch, (1+p.1.im)⁻¹ • f (harmonicPatchMap p) := by
  obtain ⟨hp,he⟩ := harmonic_patch_back hg
  let s := (harmonicPatchInv g).1
  let β := (harmonicPatchInv g).2
  have hy : s ∈ harmonicUpper := hp.1
  have ha : ContinuousOn harmonicAffine harmonicUpper :=
    continuousOn_iff_continuous_restrict.mpr harmonic_affine_cont
  have ec (t : ℂ) (ht : t ∈ harmonicUpper) :
      (harmonicAffine t)⁻¹ * g = (harmonicAffine (harmonicPlus s t))⁻¹ * R β := by
    exact (congrArg (fun x => (harmonicAffine t)⁻¹ * x) he.symm).trans
      (harmonic_affine_inv_patch ht hy β)
  have eq := harmonic_moving_average f hf hk hs _ harmonic_weight_cont 1 (harmonicPlus s)
    (fun p => (harmonicAffine p.1)⁻¹ * g * R p.2)
    (((ha.comp continuous_fst.continuousOn (fun _ h => h.1)).inv.mul continuousOn_const).mul
      (harmonic_orbit_rotation_cont.comp continuous_snd).continuousOn)
    (fun t ht => by simp only [ec t ht]; exact harmonic_polar_period f _ β)
    (fun t ht => by simp only [ec t ht]; exact harmonic_polar_period (fun x => ‖f x‖) _ β)
    (fun v => (harmonic_plus_integrable s hy v).mpr)
    (fun v => by rw [one_smul]; exact harmonic_plus_integral s hy v)
  simpa only [one_smul] using eq

omit [CompleteSpace X] in
theorem harmonic_inverse_average (f : RealPGL → X) (hf : Continuous f)
    (hk : HasCompactSupport f) (hs : tsupport f ⊆ harmonicPatchTarget)
    {g : RealPGL} (hg : g ∈ harmonicPatchTarget) :
    IntegrableOn (fun p : ℂ × ℝ => (1+p.1.im)⁻¹ • f (harmonicAffine p.1 * g * (R p.2)⁻¹))
      harmonicPatch ∧
    (∫ p in harmonicPatch, (1+p.1.im)⁻¹ • f (harmonicAffine p.1 * g * (R p.2)⁻¹)) =
      (1+(harmonicPatchInv g).1.im) •
        ∫ p in harmonicPatch, ((1+p.1.im)^2)⁻¹ • f (harmonicPatchMap p) := by
  obtain ⟨hp,he⟩ := harmonic_patch_back hg
  let s := (harmonicPatchInv g).1
  let β := (harmonicPatchInv g).2
  have hy : s ∈ harmonicUpper := hp.1
  have ha : ContinuousOn harmonicAffine harmonicUpper :=
    continuousOn_iff_continuous_restrict.mpr harmonic_affine_cont
  have ec (t : ℂ) (ht : t ∈ harmonicUpper) :
      harmonicAffine t * g = (harmonicAffine (harmonicMinus s t))⁻¹ * R β := by
    exact (congrArg (fun x => harmonicAffine t * x) he.symm).trans
      (harmonic_affine_patch ht hy β)
  have hw : ContinuousOn (fun t : ℂ => ((1+t.im)^2)⁻¹) harmonicUpper := by
    simpa only [inv_pow] using harmonic_weight_cont.pow 2
  exact harmonic_moving_average f hf hk hs _ hw (1+s.im) (harmonicMinus s)
    (fun p => harmonicAffine p.1 * g * (R p.2)⁻¹)
    (((ha.comp continuous_fst.continuousOn (fun _ h => h.1)).mul continuousOn_const).mul
      (harmonic_orbit_rotation_cont.comp continuous_snd).inv.continuousOn)
    (fun t ht => by simp only [ec t ht]; exact harmonic_polar_period_inv f _ β)
    (fun t ht => by simp only [ec t ht]; exact harmonic_polar_period_inv (fun x => ‖f x‖) _ β)
    (harmonic_minus_integrable s hy) (harmonic_minus_integral s hy)

/-- Comparison before normalizing. No sign condition on the auxiliary
test and no assumed proportionality between the two measures. -/
theorem harmonic_patch_comparison (μ : Measure RealPGL) [μ.IsHaarMeasure]
    (h : RealPGL → ℝ) (f : RealPGL → X)
    (hc : Continuous h) (hk : HasCompactSupport h) (hs : tsupport h ⊆ harmonicPatchTarget)
    (fc : Continuous f) (fk : HasCompactSupport f) (fs : tsupport f ⊆ harmonicPatchTarget) :
    (∫ p in harmonicPatch, (1+p.1.im)⁻¹ * h (harmonicPatchMap p)) • (∫ g, f g ∂μ) =
      (∫ g, h g * (1+(harmonicPatchInv g).1.im) ∂μ) •
        (∫ p in harmonicPatch, ((1+p.1.im)^2)⁻¹ • f (harmonicPatchMap p)) := by
  have hs' : tsupport (fun g => ‖h g‖) ⊆ harmonicPatchTarget := by
    apply Subset.trans _ hs
    apply closure_mono
    intro g hn he
    exact hn (by simp [he])
  obtain ⟨hi,hm⟩ := harmonic_orbit_kernels μ h f hc fc fk fs
    (fun g hg => harmonic_forward_average _ hc.norm hk.norm hs' hg)
  let A := fun (p : ℂ × ℝ) (g : RealPGL) => (harmonicAffine p.1)⁻¹ * g * R p.2
  let B := fun (p : ℂ × ℝ) (g : RealPGL) => harmonicAffine p.1 * g * (R p.2)⁻¹
  have e (p g) : A p (B p g) = g := by
    simp only [A,B,← mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right]
  have hp (p : ℂ × ℝ) := harmonic_real_translate μ (harmonicAffine p.1) (R p.2)⁻¹
  have eq := harmonic_orbit_fubini μ (volume.restrict harmonicPatch) A B e
    (fun p => (hp p).1) (fun p => (hp p).2) (fun p => (1+p.1.im)⁻¹) h f hi hm
  rw [← integral_smul,← integral_smul_const]
  refine Eq.trans ?_ (eq.trans ?_)
  · apply integral_congr_ae
    filter_upwards with g
    by_cases hfg : f g = 0
    · simp [hfg]
    have hw := (harmonic_forward_average h hc hk hs (fs (subset_tsupport f hfg))).2
    exact congrArg (fun a : ℝ => a • f g) hw.symm
  apply integral_congr_ae
  filter_upwards with g
  by_cases hhg : h g = 0
  · simp [hhg]
  have hw := (harmonic_inverse_average f fc fk fs (hs (subset_tsupport h hhg))).2
  unfold B
  rw [hw,smul_smul]

end QuadraticTwists.Hilbert.Hecke
