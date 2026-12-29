import HilbertFiniteNormalization
import HilbertSphericalScalar

/-! §24, v1 line 5475. Normalize the spherical packet on the scalar
classes by the actual local projective Haar measure at finite places. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
attribute [local instance] projMeas projBorel localPGLMeas localPGLBorel placePGLCompact
  placePGLCountable localPGLHausdorff localPGLHaar_isHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)

def sphericalHaar : Measure (ProjectiveAt w) :=
  (localPGLHaar w).map (pglAtHomeo w).symm

theorem sphericalHaar_finite : IsFiniteMeasureOnCompacts (sphericalHaar w) :=
  IsFiniteMeasureOnCompacts.map _ (pglAtHomeo w).symm

theorem sphericalHaar_preserving :
    MeasurePreserving (pglAtHomeo w).symm (localPGLHaar w) (sphericalHaar w) :=
  ⟨(pglAtHomeo w).symm.continuous.measurable,rfl⟩

theorem level_zero_unit :
    (pglAtHomeo w).symm ⁻¹' (projAt w '' {m | levelRep w 0 m}) = unitAt w := by
  rw [← spherical_zero]
  refine Eq.trans ?_ (pgl_zero_set w)
  ext x
  obtain ⟨y,rfl⟩ := (pglAtHomeo w).surjective x
  rw [Set.mem_preimage,Homeomorph.symm_apply_apply]
  exact (pglAtHomeo w).injective.mem_set_image.symm

theorem sphericalHaar_mass : sphericalHaar w (projAt w '' {m | levelRep w 0 m}) = 1 := by
  have hm : MeasurableSet (projAt w '' {m | levelRep w 0 m}) := by
    rw [← spherical_zero]
    exact (spherical_set_open w 0).measurableSet
  rw [sphericalHaar,Measure.map_apply (sphericalHaar_preserving w).measurable hm,
    level_zero_unit,localPGLHaar_unit]

theorem sphericalHaar_integral (r : ℕ) (b : ProjectiveAt w → ℂ) (hb : Continuous b) :
    (∫ x, pglShell w r x * b ((pglAtHomeo w).symm x) ∂localPGLHaar w) =
      ∫ y, sphericalTest w r y * b y ∂sphericalHaar w := by
  have hc : Continuous (sphericalTest w r) := by
    simpa [pglShell,Function.comp_def] using ((pgl_shell_regular w r).1.comp (pglAtHomeo w).continuous)
  exact (integral_map (sphericalHaar_preserving w).measurable.aemeasurable
    (hc.mul hb).aestronglyMeasurable).symm

end QuadraticTwists.Hilbert.Hecke
