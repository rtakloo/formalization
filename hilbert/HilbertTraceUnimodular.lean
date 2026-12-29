import HilbertTraceInvolutions
import HilbertArithmeticRight
import Mathlib.MeasureTheory.Group.ModularCharacter

/-! §24. Triviality of the modular character for every Haar scale.
Use Mathlib's right-translation formula and the projective involutions
of the full group. No right invariance premise is needed here. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped NNReal
section
variable {G : Type} [Group G]

theorem reversing_character (χ : G →* ℝ≥0) (g : G)
    (h : ∃ t, t*t = 1 ∧ (t*g)*(t*g) = 1) : χ g = 1 := by
  have kill (a : G) (ha : a*a = 1) : χ a = 1 := by
    have hs : χ a * χ a = 1 := by rw [← map_mul,ha,map_one]
    apply NNReal.eq
    rw [NNReal.coe_one]
    apply (mul_self_inj_of_nonneg (χ a).property zero_le_one).mp
    rw [one_mul]
    exact congrArg (fun x : ℝ≥0 => (x:ℝ)) hs
  obtain ⟨t,ht,hg⟩ := h
  have he := kill _ hg
  rwa [map_mul,kill t ht,one_mul] at he

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]

theorem reversing_unimodular (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegular]
    (h : ∀ g : G, ∃ t, t*t = 1 ∧ (t*g)*(t*g) = 1) : μ.IsMulRightInvariant := by
  constructor
  intro g
  have he : Measure.modularCharacterFun g = 1 :=
    reversing_character Measure.modularCharacter g (h g)
  rw [Measure.map_right_mul_eq_modularCharacterFun_smul,he,one_smul]

end

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 900000

variable {F : Type} [Field F] [NumberField F] [Countable F]

theorem trace_unimodular (m : Measure (TraceGroup F)) [m.IsHaarMeasure] :
    m.IsMulRightInvariant := by
  letI : T2Space (TraceGroup F) := inferInstance
  letI : SecondCountableTopology (TraceGroup F) := inferInstance
  letI : LocallyCompactSpace (TraceGroup F) := inferInstance
  letI : BorelSpace (TraceGroup F) := inferInstance
  letI : IsLocallyFiniteMeasure m := inferInstance
  letI : m.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure m
  exact reversing_unimodular m trace_involutions

theorem trace_product_right (μ : Measure (FinitePGL F)) (ν : InfinitePlace F → Measure RealPGL)
    [μ.IsHaarMeasure] [∀ j, (ν j).IsHaarMeasure] :
    (μ.prod (Measure.pi ν)).IsMulRightInvariant := by
  letI := trace_product_haar μ ν
  exact trace_unimodular (F:=F) (μ.prod (Measure.pi ν))

end QuadraticTwists.Hilbert.Hecke
