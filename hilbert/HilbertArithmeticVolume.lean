import HilbertDiagonalDiscrete
import HilbertLeftDomain
import HilbertProductExpansion

/-! §24. Haar on the finite and real factors, and the corresponding
quotient volume for the arithmetic diagonal. The local scales are
parameters at this stage. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable

abbrev TraceGroup (F : Type) [Field F] [NumberField F] :=
  FinitePGL F × (InfinitePlace F → RealPGL)

abbrev TraceQuotient (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :=
  TraceGroup F ⧸ (diagonalPGL F).range

variable {F : Type} [Field F] [NumberField F]

def finiteGroupMeas : MeasurableSpace (FinitePGL F) := borel _
attribute [local instance] finiteGroupMeas

theorem finiteGroupBorel : BorelSpace (FinitePGL F) := ⟨rfl⟩
attribute [local instance] finiteGroupBorel

variable [Countable F]

theorem finiteGroupTop : IsTopologicalGroup (FinitePGL F) := (finite_pgl_topology F).1
theorem finiteGroupHausdorff : T2Space (FinitePGL F) := (finite_pgl_topology F).2.1
theorem finiteGroupCompact : LocallyCompactSpace (FinitePGL F) := (finite_pgl_topology F).2.2.1
theorem finiteGroupCountable : SecondCountableTopology (FinitePGL F) := (finite_pgl_topology F).2.2.2

attribute [local instance] finiteGroupTop finiteGroupHausdorff finiteGroupCompact finiteGroupCountable

variable (μ : Measure (FinitePGL F)) (ν : InfinitePlace F → Measure RealPGL)

theorem trace_product_haar [μ.IsHaarMeasure] [∀ v, (ν v).IsHaarMeasure] :
    (μ.prod (Measure.pi ν)).IsHaarMeasure := by
  letI : ∀ j, SigmaFinite (ν j) := fun j => inferInstance
  letI : (Measure.pi ν).IsHaarMeasure := Measure.pi.isHaarMeasure ν
  exact Measure.prod.instIsHaarMeasure _ _

variable [IsTotallyReal F]
attribute [local instance] diagonal_discrete diagonal_countable

def traceVolume : Measure (TraceQuotient F) :=
  leftVolume (diagonalPGL F).range (μ.prod (Measure.pi ν))

theorem traceQuotientHausdorff : T2Space (TraceQuotient F) :=
  leftProjection_hausdorff (diagonalPGL F).range

omit [Countable F] in
theorem traceQuotientOpens : OpensMeasurableSpace (TraceQuotient F) :=
  leftProjection_opens (diagonalPGL F).range

variable [μ.IsHaarMeasure] [∀ v, (ν v).IsHaarMeasure]

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 900000
theorem traceVolume_finite : IsFiniteMeasureOnCompacts (traceVolume μ ν) := by
  letI := trace_product_haar μ ν
  exact leftVolume_finite (diagonalPGL F).range (μ.prod (Measure.pi ν))

theorem traceVolume_openPos : (traceVolume μ ν).IsOpenPosMeasure := by
  letI := trace_product_haar μ ν
  exact leftVolume_openPos (diagonalPGL F).range (μ.prod (Measure.pi ν))

end QuadraticTwists.Hilbert.Hecke
