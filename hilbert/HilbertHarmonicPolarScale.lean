import HilbertHarmonicPolarPatch
import Mathlib.Topology.UrysohnsLemma

/-! §24, v1 line 5516 in lines 5512–5519. Fix the local Haar scale
by a compact test inside the affine rotation chart. Both auxiliary
integrals are positive, independently of the target vector space. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Set Filter Real
open scoped Classical Topology
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
set_option maxHeartbeats 1200000

theorem harmonic_patch_normalizer :
    ∃ h : RealPGL → ℝ, Continuous h ∧ HasCompactSupport h ∧ tsupport h ⊆ harmonicPatchTarget ∧
      (∀ g, 0 ≤ h g) ∧ ∃ p ∈ harmonicPatch, h (harmonicPatchMap p) = 1 := by
  have hp : ((0:ℂ),(0:ℝ)) ∈ harmonicPatch := by
    change 0 < 1+(0:ℂ).im ∧ (0:ℝ) ∈ Ioo (-(π/2)) (π/2)
    exact ⟨by simp,by constructor <;> linarith [Real.pi_pos]⟩
  have hs := singleton_subset_iff.mpr (harmonic_patch_into hp)
  obtain ⟨K,_,hcl,hk,hs'⟩ := exists_compact_closed_between isCompact_singleton harmonic_patch_open hs
  obtain ⟨h,ho,hz,hc,hb⟩ := exists_continuous_one_zero_of_isCompact isCompact_singleton
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hk)
  refine ⟨h,h.continuous,hc,?_,fun g => (hb g).1,_,hp,ho (mem_singleton _)⟩
  apply (closure_minimal _ hcl).trans hs'
  intro g hg
  exact interior_subset (show g ∈ interior K from Classical.byContradiction fun hn => hg (hz hn))

theorem harmonic_patch_chart_pos (h : RealPGL → ℝ) (hc : Continuous h)
    (hk : HasCompactSupport h) (hs : tsupport h ⊆ harmonicPatchTarget)
    (hn : ∀ g, 0 ≤ h g) {p : ℂ × ℝ} (hp : p ∈ harmonicPatch)
    (ho : h (harmonicPatchMap p) = 1) :
    IntegrableOn (fun q : ℂ × ℝ => (1+q.1.im)⁻¹ * h (harmonicPatchMap q)) harmonicPatch ∧
    0 < ∫ q in harmonicPatch, (1+q.1.im)⁻¹ * h (harmonicPatchMap q) := by
  let K := harmonicPatchInv '' tsupport h
  have hK : IsCompact K := hk.image_of_continuousOn (harmonic_patch_inv_cont.mono hs)
  have hu : K ⊆ harmonicPatch := by
    rintro _ ⟨g,hg,rfl⟩
    exact (harmonic_patch_back (hs hg)).1
  let f := fun q : ℂ × ℝ => (1+q.1.im)⁻¹ * h (harmonicPatchMap q)
  let F := harmonicPatch.indicator f
  have hz (q : ℂ × ℝ) (hq : q ∉ K) : F q = 0 := by
    by_cases ha : q ∈ harmonicPatch
    · rw [show F q = f q from indicator_of_mem ha _]
      exact mul_eq_zero_of_right _ (Classical.byContradiction fun he =>
        hq ⟨_,subset_tsupport h he,harmonic_patch_left ha⟩)
    exact indicator_of_not_mem ha _
  have ht : ContinuousOn f harmonicPatch :=
    (((continuous_const.add (Complex.continuous_im.comp continuous_fst)).continuousOn.inv₀
      (fun _ hx => ne_of_gt hx.1))).mul (hc.comp_continuousOn harmonic_patch_cont)
  have hu' : IsOpen harmonicPatch := harmonicPatchHomeomorph.open_source
  have hf : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun q => ?_
    by_cases hq : q ∈ K
    · apply (hu'.continuousOn_iff.mp ht (hu hq)).congr
      filter_upwards [hu'.mem_nhds (hu hq)] with x hx
      exact (indicator_of_mem hx _).symm
    apply (continuousAt_const (y:=(0:ℝ))).congr
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hq] with x hx
    exact (hz x hx).symm
  have hi : Integrable F := hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hK hz)
  refine ⟨(integrable_indicator_iff hu'.measurableSet).mp hi,?_⟩
  rw [← integral_indicator hu'.measurableSet]
  apply integral_pos_of_integrable_nonneg_nonzero (x:=p) hf hi
  · intro q
    by_cases hq : q ∈ harmonicPatch
    · rw [show F q = f q from indicator_of_mem hq _]
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt hq.1)) (hn _)
    rw [show F q = 0 from indicator_of_not_mem hq _]
    exact le_rfl
  rw [show F p = f p from indicator_of_mem hp _]
  exact mul_ne_zero (inv_ne_zero (ne_of_gt hp.1)) (by rw [ho]; exact one_ne_zero)

variable (μ : Measure RealPGL) [μ.IsHaarMeasure]

theorem harmonic_patch_group_pos (h : RealPGL → ℝ) (hc : Continuous h)
    (hk : HasCompactSupport h) (hs : tsupport h ⊆ harmonicPatchTarget)
    (hn : ∀ g, 0 ≤ h g) {p : ℂ × ℝ} (hp : p ∈ harmonicPatch)
    (ho : h (harmonicPatchMap p) = 1) :
    Integrable (fun g => h g * (1+(harmonicPatchInv g).1.im)) μ ∧
    0 < ∫ g, h g * (1+(harmonicPatchInv g).1.im) ∂μ := by
  let y := fun g => 1+(harmonicPatchInv g).1.im
  have hy : ContinuousOn y harmonicPatchTarget :=
    continuousOn_const.add (Complex.continuous_im.comp_continuousOn harmonic_patch_inv_cont.fst)
  have hf : Continuous (h * y) := by
    apply continuous_of_tsupport
    intro g hg
    exact hc.continuousAt.mul (harmonic_patch_open.continuousOn_iff.mp hy
      (hs (tsupport_mul_subset_left hg)))
  have hi := hf.integrable_of_hasCompactSupport (μ:=μ) hk.mul_right
  refine ⟨hi,integral_pos_of_integrable_nonneg_nonzero (x:=harmonicPatchMap p) hf hi ?_ ?_⟩
  · intro g
    by_cases hg : h g = 0
    · simp [hg]
    exact mul_nonneg (hn g) (le_of_lt (harmonic_patch_back (hs (subset_tsupport h hg))).1.1)
  rw [ho,one_mul]
  exact ne_of_gt (harmonic_patch_back (harmonic_patch_into hp)).1.1

/-- One scalar works simultaneously for all real normed spaces.
Its definition only involves the two positive integrals, before
the orbit identity for vector-valued tests is used. -/
theorem harmonic_patch_scale_exists :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X],
      (∀ (h : RealPGL → ℝ) (f : RealPGL → X),
        Continuous h → HasCompactSupport h → tsupport h ⊆ harmonicPatchTarget →
        Continuous f → HasCompactSupport f → tsupport f ⊆ harmonicPatchTarget →
        (∫ p in harmonicPatch, (1+p.1.im)⁻¹ * h (harmonicPatchMap p)) • (∫ g, f g ∂μ) =
          (∫ g, h g * (1+(harmonicPatchInv g).1.im) ∂μ) •
            (∫ p in harmonicPatch, ((1+p.1.im)^2 : ℝ)⁻¹ • f (harmonicPatchMap p))) →
      ∀ f : RealPGL → X, Continuous f → HasCompactSupport f → tsupport f ⊆ harmonicPatchTarget →
        (∫ g, f g ∂μ) = C • ∫ p in harmonicPatch,
          ((1+p.1.im)^2 : ℝ)⁻¹ • f (harmonicPatchMap p) := by
  obtain ⟨h,hc,hk,hs,hn,_,hp,ho⟩ := harmonic_patch_normalizer
  have hd := (harmonic_patch_chart_pos h hc hk hs hn hp ho).2
  have hn' := (harmonic_patch_group_pos μ h hc hk hs hn hp ho).2
  refine ⟨_,div_pos hn' hd,?_⟩
  intro X _ _ law f hf hf' sub
  have eq := law h f hc hk hs hf hf' sub
  rw [div_eq_inv_mul,mul_smul,← eq,inv_smul_smul₀ hd.ne']

/-- Independently normalizing on any other compact test gives the
same scalar once both charts integrate all scalar tests correctly. -/
theorem harmonic_patch_scale_unique {C D : ℝ}
    (hC : ∀ f : RealPGL → ℝ, Continuous f → HasCompactSupport f →
      tsupport f ⊆ harmonicPatchTarget → (∫ g, f g ∂μ) = C • ∫ p in harmonicPatch,
        ((1+p.1.im)^2 : ℝ)⁻¹ • f (harmonicPatchMap p))
    (hD : ∀ f : RealPGL → ℝ, Continuous f → HasCompactSupport f →
      tsupport f ⊆ harmonicPatchTarget → (∫ g, f g ∂μ) = D • ∫ p in harmonicPatch,
        ((1+p.1.im)^2 : ℝ)⁻¹ • f (harmonicPatchMap p)) : C = D := by
  obtain ⟨h,hc,hk,hs,hn,p,_,ho⟩ := harmonic_patch_normalizer
  have pos := integral_pos_of_integrable_nonneg_nonzero (x := harmonicPatchMap p) hc
    (hc.integrable_of_hasCompactSupport (μ:=μ) hk) hn (by rw [ho]; exact one_ne_zero)
  have eq := hC h hc hk hs
  have eq' := hD h hc hk hs
  rw [smul_eq_mul] at eq eq'
  rw [eq] at pos
  exact mul_right_cancel₀ (right_ne_zero_of_mul pos.ne') (eq.symm.trans eq')

end QuadraticTwists.Hilbert.Hecke
