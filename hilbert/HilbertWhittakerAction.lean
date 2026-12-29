import HilbertWhittakerLinear

/-! §24. Restrict right translation to all classes with continuous
representatives. Only the initial vector needs to lie in the smaller
subspace used to evaluate the WW integral. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped ComplexConjugate
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable trace_product_haar traceVolume_openPos
  adelicMeas adelicBorel trace_product_right

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2000000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    (m : Measure (FinitePGL F)) (ν : InfinitePlace F → Measure RealPGL)
    [m.IsHaarMeasure] [∀ j, (ν j).IsHaarMeasure]
local notation "Ω" => traceVolume m ν
local notation "B" => continuousClasses Ω
local notation "ev" => evaluation B (continuousClasses_reps Ω)

theorem continuousRight_mem (g : TraceGroup F) (u : B) :
    traceRight m ν g u.val ∈ B :=
  ⟨_,rightEvaluation_cont m ν B (continuousClasses_reps Ω) u g,
    rightEvaluation_ae m ν B (continuousClasses_reps Ω) u g⟩

def continuousRight (g : TraceGroup F) : B →ₗ[ℂ] B where
  toFun u := ⟨_,continuousRight_mem m ν g u⟩
  map_add' u w := Subtype.ext (map_add (traceRight m ν g) u.val w.val)
  map_smul' c u := Subtype.ext (map_smul (traceRight m ν g) c u.val)

theorem continuousRight_val (g : TraceGroup F) (u : B) :
    (continuousRight m ν g u).val = traceRight m ν g u.val := rfl

theorem continuousRight_one (u : B) : continuousRight m ν 1 u = u :=
  Subtype.ext (traceRight_one m ν u.val)

theorem continuousRight_mul (g h : TraceGroup F) (u : B) :
    continuousRight m ν (g*h) u = continuousRight m ν g (continuousRight m ν h u) :=
  Subtype.ext (traceRight_mul m ν g h u.val)

attribute [local instance] fieldMeas addA axisAction axisConst axisMeas axisInv
  localMeas localBorel localProper hHaar
variable (v : InfinitePlace F) (E : Finset (FinitePlace F))
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (hc : ∀ w, BallConductor (F:=F) w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (hbad : ∀ w ∉ E, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    (ψ : AdeleRing (𝓞 F) F → ℂ)
    (hpψ : ∀ b : F, ψ (algebraMap F (AdeleRing (𝓞 F) F) b) = 1)
    (productψ : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) *
      ∏ j, charOne (archCoord j (y.1 j)))
    (μ : Measure (AdeleRing (𝓞 F) F)) [μ.IsAddHaarMeasure]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s μ)

variable [μ.Regular] (vol : (μ.restrict s).real Set.univ = 1)

local notation "W" => whittakerLinear v E τ L hc hbad ψ hpψ productψ μ s axis vol Ω

theorem whittakerLinear_right (g : TraceGroup F) (u : B) :
    W (continuousRight m ν g u) = whittakerAxis ψ μ s (fun y => ev y u) g := by
  exact whittakerAxis_traceRight m ν B (continuousClasses_reps Ω) u g ψ μ s
    (evaluation_cont B (continuousClasses_reps Ω) (continuousRight m ν g u))
    (evaluation_ae B (continuousClasses_reps Ω) (continuousRight m ν g u))

theorem whittakerLinear_unipotent (b : AdeleRing (𝓞 F) F) (u : B) :
    W (continuousRight m ν (axisUnipotent b) u) = ψ b * W u := by
  rw [whittakerLinear_right]
  have he := whittakerAxis_equivariant v E τ L hc hbad ψ hpψ productψ μ s axis
    (fun y => ev y u) b 1
  rw [mul_one] at he
  exact he

theorem whittakerLinear_delta (V : Submodule ℂ (Lp ℂ 2 Ω)) (h : ContinuousReps V) (u : V) :
    W (continuousRight m ν (axisDelta E τ L) (continuousClasses_inclusion V h u)) =
      ∫ x in s, (conj (ψ x) • evaluation V h (traceAxis E τ L x)) u ∂μ := by
  rw [whittakerLinear_right,evaluation_inclusion,whittakerAxis_delta]
  rfl

end QuadraticTwists.Hilbert.Hecke
