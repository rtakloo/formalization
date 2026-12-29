import HilbertWhittakerRight

/-! §24. The linear domain consists of all L² classes admitting
continuous representatives. We do not assume that the period is a
bounded functional for the L² norm. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical ComplexConjugate

section Representatives
variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] (m : Measure Y)

def continuousClasses : Submodule ℂ (Lp ℂ 2 m) where
  carrier := {u | ∃ f : Y → ℂ, Continuous f ∧ ⇑u =ᵐ[m] f}
  zero_mem' := ⟨0,continuous_const,Lp.coeFn_zero ℂ 2 m⟩
  add_mem' := by
    rintro u v ⟨f,hf,hu⟩ ⟨g,hg,hv⟩
    exact ⟨f+g,hf.add hg,(Lp.coeFn_add u v).trans (hu.add hv)⟩
  smul_mem' := by
    rintro c u ⟨f,hf,hu⟩
    exact ⟨c • f,(continuous_const (y:=c)).smul hf,
      (Lp.coeFn_smul c u).trans (hu.const_smul c)⟩

theorem continuousClasses_reps : ContinuousReps (continuousClasses m) :=
  fun u => u.property

variable {m} (V : Submodule ℂ (Lp ℂ 2 m)) (h : ContinuousReps V)

include h in
theorem continuousClasses_le : V ≤ continuousClasses m :=
  fun u hu => h ⟨u,hu⟩

def continuousClasses_inclusion : V →ₗ[ℂ] continuousClasses m :=
  Submodule.inclusion (continuousClasses_le V h)

variable [m.IsOpenPosMeasure]

theorem evaluation_across (W : Submodule ℂ (Lp ℂ 2 m)) (k : ContinuousReps W)
    (u : V) (v : W) (e : u.val = v.val) :
    (fun y => evaluation V h y u) = (fun y => evaluation W k y v) := by
  apply evaluation_unique V h u (evaluation_cont W k v)
  rw [e]
  exact evaluation_ae W k v

theorem evaluation_inclusion (u : V) :
    (fun y => evaluation (continuousClasses m) (continuousClasses_reps m) y
      (continuousClasses_inclusion V h u)) = (fun y => evaluation V h y u) :=
  evaluation_across _ _ V h _ u rfl

end Representatives

variable {F : Type} [Field F] [NumberField F] [Countable F] [IsTotallyReal F]
attribute [local instance] realPGLMeas finiteGroupMeas adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
  localMeas localBorel localProper hHaar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2000000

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
    (Ω : Measure (TraceQuotient F)) [Ω.IsOpenPosMeasure]

local notation "B" => continuousClasses Ω
local notation "ev" => evaluation B (continuousClasses_reps Ω)

def whittakerLinear : B →ₗ[ℂ] ℂ where
  toFun u := whittakerAxis ψ μ s (fun y => ev y u) 1
  map_add' := by
    intro u w
    have hi (z : B) := whittakerAxis_integrable v E τ L hc hbad ψ hpψ productψ μ s axis vol
      _ (evaluation_cont B (continuousClasses_reps Ω) z) 1
    simp only [whittakerAxis,map_add,mul_add]
    exact integral_add (hi u) (hi w)
  map_smul' := by
    intro c u
    simp only [whittakerAxis,map_smul,smul_eq_mul,RingHom.id_apply]
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_left_comm _ c _)

theorem whittakerLinear_inclusion (W : Submodule ℂ (Lp ℂ 2 Ω)) (k : ContinuousReps W) (u : W) :
    whittakerLinear v E τ L hc hbad ψ hpψ productψ μ s axis vol Ω
      (continuousClasses_inclusion W k u) =
        whittakerAxis ψ μ s (fun y => evaluation W k y u) 1 := by
  change whittakerAxis ψ μ s (fun y => ev y (continuousClasses_inclusion W k u)) 1 = _
  rw [evaluation_inclusion]

end QuadraticTwists.Hilbert.Hecke
