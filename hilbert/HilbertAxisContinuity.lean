import HilbertRestrictedReindex
import HilbertArithmeticAxis

/-! §24, v1 lines 5416–5422. Continuity of the translated
unipotent axis on the whole adèle ring. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain Filter
variable {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalRing K]

theorem axisUnit_cont : Continuous (axisUnit (K:=K)) := by
  apply Units.continuous_iff.mpr
  constructor
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    fin_cases i <;> fin_cases j <;> simp [axisUnit,continuous_const,continuous_id']
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [axisUnit,continuous_const,continuous_neg]

theorem axisClass_cont : Continuous (fun x : K => localClass (axisUnit x)) :=
  QuotientGroup.continuous_mk.comp axisUnit_cont

variable {F : Type} [Field F] [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "Q" => HeightOneSpectrum (𝓞 F)

theorem axis_integral (w : FinitePlace F) (u : fieldAt w)
    (h : u ∈ w.maximalIdeal.adicCompletionIntegers F) :
    localClass (axisUnit u) ∈ unitAt w := by
  have hu : ‖u‖ ≤ 1 := (completion_le w.maximalIdeal _).mpr h
  refine ⟨axisUnit u,⟨?_,?_⟩,rfl⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [axisUnit,hu]
  simp [axisUnit,Matrix.det_fin_two]

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

theorem axisFinite_cont : Continuous (axisFinite (F:=F)) := by
  let g : FiniteAdeleRing (𝓞 F) F → FinitePGL F := fun x => axisFinite (0,x)
  have hc : Continuous g :=
    restricted_reindex_cont (X:=fun v : Q => v.adicCompletion F)
      (fun v => v.adicCompletionIntegers F) unitAt
      FinitePlace.maximalIdeal FinitePlace.maximalIdeal_injective
      (fun _ x => localClass (axisUnit x)) (fun _ => axisClass_cont)
      (fun w _ h => axis_integral w _ h) g (fun _ _ => rfl)
  exact hc.comp (continuous_snd : Continuous (fun z : U => z.2))

variable [IsTotallyReal F]
theorem axisReal_cont : Continuous (axisReal (F:=F)) := by
  apply continuous_pi
  intro j
  have hr : Continuous (fun z : U => archCoord j (z.1 j)) :=
    (InfinitePlace.Completion.isometryEquivRealOfIsReal (IsTotallyReal.isReal j)).continuous.comp
      ((continuous_apply j).comp (continuous_fst : Continuous (fun z : U => z.1)))
  exact axisClass_cont.comp hr

variable [Countable F] (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
attribute [local instance] finiteGroupTop

theorem translatedAxis_cont : Continuous (translatedAxis E τ L) :=
  (axisFinite_cont.mul continuous_const).prodMk axisReal_cont

theorem traceAxis_cont : Continuous (traceAxis E τ L) :=
  (leftProjection_cont _).comp (translatedAxis_cont E τ L)

end QuadraticTwists.Hilbert.Hecke
