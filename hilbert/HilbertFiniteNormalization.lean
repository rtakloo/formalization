import HilbertArithmeticVolume

/-! §24, v1 lines 5474–5475. Assign unit mass to the integral
projective subgroup at each finite place, and to the entire integral
subgroup of the restricted product, independently of the ideal. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory TopologicalSpace
open scoped Classical
attribute [local instance] finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff
  finiteGroupCompact finiteGroupCountable
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F

section Local
variable (w : FinitePlace F)

def localPGLMeas : MeasurableSpace (LocalPGL (fieldAt w)) := borel _
attribute [local instance] localPGLMeas
theorem localPGLBorel : BorelSpace (LocalPGL (fieldAt w)) := ⟨rfl⟩
attribute [local instance] localPGLBorel

theorem placePGLCompact : LocallyCompactSpace (LocalPGL (fieldAt w)) := by
  letI := completion_proper w.maximalIdeal
  exact localPGLCompact

theorem placePGLCountable : SecondCountableTopology (LocalPGL (fieldAt w)) := by
  letI := completion_proper w.maximalIdeal
  exact localPGLCountable

attribute [local instance] placePGLCompact placePGLCountable localPGLHausdorff

def placeUnitWindow : PositiveCompacts (LocalPGL (fieldAt w)) :=
  ⟨⟨unitAt w,integralPGL_compact w⟩,1,
    (integralPGL_open w).interior_eq.symm ▸ (integralPGL (fieldAt w)).one_mem⟩

def localPGLHaar : Measure (LocalPGL (fieldAt w)) := Measure.haarMeasure (placeUnitWindow w)

theorem localPGLHaar_isHaar : (localPGLHaar w).IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

theorem localPGLHaar_unit : localPGLHaar w (unitAt w) = 1 :=
  Measure.haarMeasure_self (K₀:=placeUnitWindow w)

end Local

theorem finiteWindow_open (T : Finset P) :
    IsOpen (restrictedWindow (unitAt (F:=F)) T) := by
  letI : ∀ w : P, T2Space (LocalPGL (fieldAt w)) := fun _ => localPGLHausdorff
  exact (restricted_window_clopen unitAt T integralPGL_open
    (fun w => (integralPGL_compact w).isClosed)).isOpen

def finiteUnitWindow (F : Type) [Field F] [NumberField F] : PositiveCompacts (FinitePGL F) := by
  refine ⟨⟨restrictedWindow unitAt ∅,?_⟩,1,?_⟩
  · have h := restricted_box_compact (unitAt (F:=F)) ∅ unitAt integralPGL_compact
      (fun _ _ => Set.Subset.rfl)
    simpa [restrictedWindow] using h
  · apply mem_interior_iff_mem_nhds.mpr
    exact (finiteWindow_open ∅).mem_nhds (fun w _ => (integralPGL (fieldAt w)).one_mem)

def finitePGLHaar (F : Type) [Field F] [NumberField F] [Countable F] : Measure (FinitePGL F) :=
  Measure.haarMeasure (finiteUnitWindow F)

variable (F) [Countable F]

theorem finitePGLHaar_isHaar : (finitePGLHaar F).IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

theorem finitePGLHaar_unit : finitePGLHaar F (restrictedWindow unitAt ∅) = 1 :=
  Measure.haarMeasure_self (K₀:=finiteUnitWindow F)

end QuadraticTwists.Hilbert.Hecke
