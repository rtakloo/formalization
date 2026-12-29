import HilbertSphericalHaar
import HilbertTraceShift
import HilbertTraceComponents

/-! §24, line 5475. The exceptional model has an invariant measure
whose scale is its actual level-zero mass. Positivity alone is not
a normalization. Use the model before the different translation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
attribute [local instance] localMeas localBorel localProper hHaar
  localPGLMeas localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
  {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
  {label : L.D.Ω → LocalLabel} {x : L.D.Ω → ℝ}
  (A : LocalFamily w L.D L.ψ L.P L.h L.H label x)

theorem original_level :
    originalEquiv w L ⁻¹' (A.levels 0 : Set L.D.G) = unitAt w := by
  rw [← level_zero_unit]
  ext g
  rw [Set.mem_preimage,SetLike.mem_coe,A.member,Set.mem_preimage]
  constructor
  · rintro ⟨m,hm,he⟩
    exact ⟨m,hm,L.H.e.injective he⟩
  rintro ⟨m,hm,he⟩
  exact ⟨m,hm,congrArg L.H.e he⟩

theorem original_image :
    originalEquiv w L '' unitAt w = (A.levels 0 : Set L.D.G) := by
  rw [← original_level w L A,Set.image_preimage_eq _ (originalEquiv w L).surjective]

theorem original_mass :
    (localPGLHaar w).map (originalEquiv w L) (A.levels 0) = 1 := by
  have hm : Measurable (originalEquiv w L) := (originalEquiv w L).continuous.measurable
  rw [Measure.map_apply hm (A.opn 0).measurableSet,
    original_level w L A,localPGLHaar_unit]

theorem original_scale :
    L.D.μ = L.D.μ (A.levels 0) • (localPGLHaar w).map (originalEquiv w L) := by
  let e := (originalEquiv w L).toHomeomorph
  letI : SecondCountableTopology L.D.G := e.symm.secondCountableTopology
  letI : LocallyCompactSpace L.D.G := e.locallyCompactSpace_iff.mp inferInstance
  letI := trace_sigma_finite w L
  let ρ := (localPGLHaar w).map (originalEquiv w L)
  have he : ρ (A.levels 0) = 1 := original_mass w L A
  have h := measure_eq_div_smul L.D.μ ρ (he.trans_ne one_ne_zero) (he.trans_ne ENNReal.one_ne_top)
  rw [he,div_one] at h
  exact h

theorem original_preserving_iff :
    MeasurePreserving (originalEquiv w L) (localPGLHaar w) L.D.μ ↔ L.D.μ (A.levels 0) = 1 := by
  constructor
  · intro h
    rw [← h.map_eq,original_mass w L A]
  intro h
  refine ⟨(originalEquiv w L).continuous.measurable,?_⟩
  exact ((original_scale w L A).trans (by rw [h,one_smul])).symm

theorem original_integral (h : L.D.μ (A.levels 0) = 1) (b : L.D.G → ℂ)
    (hb : Continuous b) :
    (∫ g, originalAt w L ((pglAtHomeo w).symm g) * b (originalEquiv w L g) ∂localPGLHaar w) =
      ∫ y, L.B.f y * b y ∂L.D.μ := by
  have hp := (original_preserving_iff w L A).mpr h
  rw [← hp.map_eq]
  exact (integral_map hp.measurable.aemeasurable
    (L.B.smooth.1.continuous.mul hb).aestronglyMeasurable).symm

end QuadraticTwists.Hilbert.Hecke
