import HilbertMulHaarProjection
import HilbertFiniteNormalization

/-! §24. On the cylinder integral outside T, projection to T
transports the finite Haar measure to the product of local Haar
measures. In particular no volume scalar depends on T. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter
open scoped Classical
attribute [local instance] finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff
  finiteGroupCompact finiteGroupCountable localPGLMeas localPGLBorel placePGLCompact
  placePGLCountable localPGLHausdorff localPGLHaar_isHaar finitePGLHaar_isHaar
variable {F : Type} [Field F] [NumberField F] (T : Finset (FinitePlace F))

abbrev FiniteCoordinates (T : Finset (FinitePlace F)) := ∀ w : T, LocalPGL (fieldAt w.val)

def finiteCylinder : Subgroup (FinitePGL F) where
  carrier := restrictedWindow unitAt T
  one_mem' := fun w _ => (integralPGL (fieldAt w)).one_mem
  mul_mem' := fun hx hy w hw => (integralPGL (fieldAt w)).mul_mem (hx w hw) (hy w hw)
  inv_mem' := fun hx w hw => (integralPGL (fieldAt w)).inv_mem (hx w hw)

def finiteProjection : FinitePGL F →* FiniteCoordinates T where
  toFun x w := x w.val
  map_one' := rfl
  map_mul' _ _ := rfl

theorem finiteProjection_measurable : Measurable (finiteProjection T) :=
  measurable_pi_iff.mpr fun w => (restricted_eval unitAt w.val).measurable

theorem finiteProjection_lift (y : FiniteCoordinates T) :
    ∃ x ∈ finiteCylinder T, finiteProjection T x = y := by
  let a := fun w : FinitePlace F => if h : w ∈ T then y ⟨w,h⟩ else (1 : LocalPGL (fieldAt w))
  have hi (w : FinitePlace F) (hw : w ∉ T) : a w ∈ unitAt w := by
    rw [show a w = 1 from dif_neg hw]
    exact (integralPGL (fieldAt w)).one_mem
  have ha : ∀ᶠ w in cofinite, a w ∈ unitAt w :=
    eventually_cofinite.mpr (T.finite_toSet.subset fun w hw => by
      by_contra hn
      exact hw (hi w hn))
  refine ⟨⟨a,ha⟩,hi,?_⟩
  funext w
  exact dif_pos w.property

def finiteUnitBox : Set (FiniteCoordinates T) := Set.univ.pi fun w : T => unitAt w.val

theorem finiteUnitBox_open : IsOpen (finiteUnitBox T) :=
  isOpen_set_pi Set.finite_univ (fun w _ => integralPGL_open w.val)

theorem finiteUnitBox_volume :
    Measure.pi (fun w : T => localPGLHaar w.val) (finiteUnitBox T) = 1 := by
  unfold finiteUnitBox
  rw [Measure.pi_pi]
  simp [localPGLHaar_unit]

theorem finiteUnitBox_preimage :
    finiteProjection T ⁻¹' finiteUnitBox T ∩ (finiteCylinder T : Set (FinitePGL F)) =
      restrictedWindow unitAt ∅ := by
  ext x
  constructor
  · rintro ⟨hu,hc⟩ w _
    by_cases hw : w ∈ T
    · exact hu ⟨w,hw⟩ (Set.mem_univ _)
    exact hc w hw
  intro h
  exact ⟨fun w _ => h w.val (by simp),fun w _ => h w (by simp)⟩

variable [Countable F]

set_option maxHeartbeats 800000 in
theorem finitePGL_factor :
    MeasurePreserving (finiteProjection T)
      ((finitePGLHaar F).restrict (finiteCylinder T))
      (Measure.pi (fun w : T => localPGLHaar w.val)) := by
  letI : ∀ w : T, SigmaFinite (localPGLHaar w.val) := fun _ => inferInstance
  letI : (Measure.pi (fun w : T => localPGLHaar w.val)).IsMulLeftInvariant :=
    Measure.pi.isMulLeftInvariant _
  refine mul_haar_projection _ _ _ _ (finiteProjection_measurable T)
    (finiteProjection_lift T) (finiteUnitBox T) (finiteUnitBox_open T)
    ⟨1,fun w _ => (integralPGL (fieldAt w.val)).one_mem⟩ ?_ ?_ ?_
  · rw [finiteUnitBox_volume]; exact one_ne_zero
  · rw [finiteUnitBox_volume]; exact ENNReal.one_ne_top
  rw [finiteUnitBox_preimage,finitePGLHaar_unit,finiteUnitBox_volume]

theorem finitePGL_integral {f : FiniteCoordinates T → ℂ}
    (hf : AEStronglyMeasurable f (Measure.pi (fun w : T => localPGLHaar w.val))) :
    (∫ x in finiteCylinder T, f (finiteProjection T x) ∂finitePGLHaar F) =
      ∫ y, f y ∂Measure.pi (fun w : T => localPGLHaar w.val) := by
  have hp := finitePGL_factor T
  rw [← hp.map_eq] at hf ⊢
  exact (integral_map hp.measurable.aemeasurable hf).symm

theorem finitePGL_supported {f : FiniteCoordinates T → ℂ}
    (hf : Integrable f (Measure.pi (fun w : T => localPGLHaar w.val)))
    (g : FinitePGL F → ℂ)
    (inside : ∀ x ∈ finiteCylinder T, g x = f (finiteProjection T x))
    (outside : ∀ x ∉ finiteCylinder T, g x = 0) :
    Integrable g (finitePGLHaar F) ∧
      (∫ x, g x ∂finitePGLHaar F) = ∫ y, f y ∂Measure.pi (fun w : T => localPGLHaar w.val) := by
  have hm : MeasurableSet (finiteCylinder T : Set (FinitePGL F)) :=
    (finiteWindow_open T).measurableSet
  have he : g = (finiteCylinder T : Set (FinitePGL F)).indicator (f ∘ finiteProjection T) := by
    funext x
    by_cases h : x ∈ finiteCylinder T
    · exact (inside x h).trans (Set.indicator_of_mem h (f ∘ finiteProjection T)).symm
    exact (outside x h).trans (Set.indicator_of_not_mem h (f ∘ finiteProjection T)).symm
  rw [he,integral_indicator hm,integrable_indicator_iff hm]
  exact ⟨((finitePGL_factor T).integrable_comp hf.aestronglyMeasurable).mpr hf,
    finitePGL_integral T hf.aestronglyMeasurable⟩

end QuadraticTwists.Hilbert.Hecke
