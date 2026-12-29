import HilbertHarmonicPolarPatch
import HilbertHarmonicPolarHaar

/-! §24, lines 5512–5513 in the real place calculation of lines 5512–5519.
Use a scalar absolute orbit average on the support of the vector test
to control the joint kernel before any interchange of Haar integrals. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Set
open scoped Classical
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
set_option maxHeartbeats 1400000
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem harmonic_orbit_rotation_cont : Continuous (fun θ => realClass (klRotation θ)) := by
  have hrot : Continuous klRotation := by
    have hv : Continuous (fun t => (klRotation t).val) := by
      change Continuous klRotationMat
      apply continuous_matrix
      intro i j
      fin_cases i <;> fin_cases j <;> simp [klRotationMat] <;> fun_prop
    refine Units.continuous_iff.mpr ⟨hv,?_⟩
    simp only [Matrix.coe_units_inv]
    apply continuous_iff_continuousAt.mpr
    intro t
    have hi : ContinuousAt Ring.inverse (klRotation t).val.det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (real_det_ne _)
    exact (continuousAt_matrix_inv _ hi).comp (f:=fun y => (klRotation y).val) hv.continuousAt
  exact (show Continuous realClass from continuous_quot_mk).comp hrot

local notation "Z" => ℂ × ℝ
local notation "A" => fun (p : Z) (g : RealPGL) =>
  (harmonicAffine (Prod.fst p))⁻¹ * g * realClass (klRotation (Prod.snd p))
local notation "B" => fun (p : Z) (g : RealPGL) =>
  harmonicAffine (Prod.fst p) * g * (realClass (klRotation (Prod.snd p)))⁻¹
local notation "d" => fun p : Z => (1+Complex.im (Prod.fst p))⁻¹
local notation "ν" => Measure.restrict (volume : Measure Z) harmonicPatch

theorem harmonic_orbit_measurable (μ : Measure RealPGL) [μ.IsHaarMeasure]
    (h : RealPGL → ℝ) (f : RealPGL → X) (hc : Continuous h) (fc : Continuous f) :
    AEStronglyMeasurable (fun p : RealPGL × Z => (d p.2 * h (A p.2 p.1)) • f p.1) (μ.prod ν) ∧
    AEStronglyMeasurable (fun p : RealPGL × Z => h p.1 • d p.2 • f (B p.2 p.1)) (μ.prod ν) := by
  let S := (univ : Set RealPGL) ×ˢ harmonicPatch
  have hs : MeasurableSet S :=
    MeasurableSet.univ.prod harmonicPatchHomeomorph.open_source.measurableSet
  have hp : ContinuousOn (fun p : RealPGL × Z => p.2.1) S :=
    (continuous_fst.comp continuous_snd).continuousOn
  have ha : ContinuousOn harmonicAffine harmonicUpper :=
    continuousOn_iff_continuous_restrict.mpr harmonic_affine_cont
  have hu : ContinuousOn (fun p : RealPGL × Z => harmonicAffine p.2.1) S :=
    ha.comp hp (fun _ hx => hx.2.1)
  have hr : ContinuousOn (fun p : RealPGL × Z => realClass (klRotation p.2.2)) S :=
    (harmonic_orbit_rotation_cont.comp (continuous_snd.comp continuous_snd)).continuousOn
  have hd : ContinuousOn (fun p : RealPGL × Z => d p.2) S :=
    (continuousOn_const.add (Complex.continuous_im.comp_continuousOn hp)).inv₀
      (fun p hx => (show 0 < 1+p.2.1.im from hx.2.1).ne')
  have e : μ.prod ν = (μ.prod volume).restrict S := by
    unfold S
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [e]
  constructor
  · apply ContinuousOn.aestronglyMeasurable _ hs
    exact (hd.mul (hc.comp_continuousOn ((hu.inv.mul continuous_fst.continuousOn).mul hr))).smul
      (fc.comp continuous_fst).continuousOn
  apply ContinuousOn.aestronglyMeasurable _ hs
  exact (hc.comp continuous_fst).continuousOn.smul (hd.smul
    (fc.comp_continuousOn ((hu.mul continuous_fst.continuousOn).mul hr.inv)))

/-- Absolute mass of a weighted forward orbit. Off the support of f there
is no orbit hypothesis, even if the orbit never meets the chart. -/
theorem harmonic_orbit_slice (h : RealPGL → ℝ) (f : RealPGL → X)
    (fs : tsupport f ⊆ harmonicPatchTarget)
    (avg : ∀ g ∈ harmonicPatchTarget,
      IntegrableOn (fun p : Z => d p • |h (A p g)|) harmonicPatch ∧
      (∫ p in harmonicPatch, d p • |h (A p g)|) =
        ∫ p in harmonicPatch, d p • |h (harmonicPatchMap p)|)
    (g : RealPGL) :
    IntegrableOn (fun p : Z => ‖(d p * h (A p g)) • f g‖) harmonicPatch ∧
    (∫ p in harmonicPatch, ‖(d p * h (A p g)) • f g‖) =
      (∫ p in harmonicPatch, d p • |h (harmonicPatchMap p)|) * ‖f g‖ := by
  by_cases hfg : f g = 0
  · simp [hfg]
  obtain ⟨hi,he⟩ := avg g (fs (subset_tsupport f hfg))
  have eq : (fun p : Z => ‖(d p * h (A p g)) • f g‖) =ᵐ[ν]
      fun p => (d p • |h (A p g)|) * ‖f g‖ := by
    filter_upwards [ae_restrict_mem harmonicPatchHomeomorph.open_source.measurableSet] with p hp
    have hd : 0 < d p := inv_pos.mpr (show 0 < 1+p.1.im from hp.1)
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hd,smul_eq_mul]
  refine ⟨(hi.mul_const ‖f g‖).congr eq.symm,?_⟩
  rw [integral_congr_ae eq,integral_mul_const,he]

/-- The exact two inputs for harmonic_orbit_fubini. Only a scalar
one-variable average is required, before any exchange of integrals. -/
theorem harmonic_orbit_kernels (μ : Measure RealPGL) [μ.IsHaarMeasure]
    (h : RealPGL → ℝ) (f : RealPGL → X) (hc : Continuous h) (fc : Continuous f)
    (fk : HasCompactSupport f) (fs : tsupport f ⊆ harmonicPatchTarget)
    (avg : ∀ g ∈ harmonicPatchTarget,
      IntegrableOn (fun p : Z => d p • |h (A p g)|) harmonicPatch ∧
      (∫ p in harmonicPatch, d p • |h (A p g)|) =
        ∫ p in harmonicPatch, d p • |h (harmonicPatchMap p)|) :
    Integrable (fun p : RealPGL × Z => (d p.2 * h (A p.2 p.1)) • f p.1) (μ.prod ν) ∧
    AEStronglyMeasurable (fun p : RealPGL × Z => h p.1 • d p.2 • f (B p.2 p.1)) (μ.prod ν) := by
  obtain ⟨hu,hv⟩ := harmonic_orbit_measurable μ h f hc fc
  refine ⟨(integrable_prod_iff hu).mpr ⟨?_,?_⟩,hv⟩
  · filter_upwards [hu.prodMk_left] with g hg
    exact (integrable_norm_iff hg).mp (harmonic_orbit_slice h f fs avg g).1
  have hi : Integrable f μ := fc.integrable_of_hasCompactSupport fk
  refine (hi.norm.const_mul (∫ p in harmonicPatch, d p • |h (harmonicPatchMap p)|)).congr ?_
  filter_upwards with g
  exact (harmonic_orbit_slice h f fs avg g).2.symm

end QuadraticTwists.Hilbert.Hecke
