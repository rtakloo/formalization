import HilbertWhittakerLinear
import HilbertWhittakerBaire
import HilbertWhittakerInsertion
import HilbertWhittakerDescent

/-! §24. The global Whittaker functional is continuous after a
continuous linear insertion of a first-countable Baire vector space.
The assertion concerns the topology of the inserting space. It makes
no boundedness assertion on the full L² space. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable trace_product_haar traceVolume_openPos
  adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
  localMeas localBorel localProper hHaar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2000000
variable {F : Type} [Field F] [NumberField F] [Countable F] [IsTotallyReal F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "Λ" => MonoidHom.range (diagonalPGL F)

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

include L in
theorem whittaker_origin_axis :
    Continuous (fun x : U => leftProjection Λ (axisUnipotent x * 1)) ∧
      ∀ (b : F) (x : U), leftProjection Λ (axisUnipotent (b +ᵥ x) * 1) =
        leftProjection Λ (axisUnipotent x * 1) := by
  have h : Continuous (quotientRight Λ ((axisDelta E τ L)⁻¹ * 1)) :=
    (quotientRight_joint Λ).comp (continuous_const.prodMk continuous_id)
  constructor
  · exact (h.comp (traceAxis_cont E τ L)).congr (traceAxis_to_group E τ L 1)
  intro b x
  rw [← traceAxis_to_group E τ L 1,← traceAxis_to_group E τ L 1,traceAxis_period]

variable (m : Measure (FinitePGL F)) (ν : InfinitePlace F → Measure RealPGL)
    [m.IsHaarMeasure] [∀ j, (ν j).IsHaarMeasure]
    {Z : Type} [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
    [IsTopologicalAddGroup Z] [ContinuousSMul ℂ Z] [FirstCountableTopology Z] [BaireSpace Z]

local notation "Ω" => traceVolume m ν
local notation "W" => whittakerLinear v E τ L hc hbad ψ hpψ productψ μ s axis vol Ω

theorem whittakerLinear_smooth (T : Z →ₗ[ℂ] continuousClasses Ω) (hT : Continuous T) :
    Continuous ((W).comp T) := by
  letI : T2Space U := by
    unfold AdeleRing InfiniteAdeleRing IsDedekindDomain.FiniteAdeleRing
    infer_instance
  have hτ := fun w => conductor_character w (hc w)
  have hτ0 (w : FinitePlace F) (hw : w ∉ E) (z) (hz : z ∈ w.maximalIdeal.adicCompletionIntegers F) :
      τ w z = 1 := by
    apply (hc w).trivial
    rw [hbad w hw,pow_zero]
    exact (completion_le _ _).mpr hz
  have hm : Measurable ψ := character_meas E ψ τ (fun w => (hτ w).1) hτ0 productψ place_id
  obtain ⟨_,hn⟩ := product_character v E ψ τ (by simpa using hpψ 0)
    (fun w => (hτ w).2) hτ0 productψ
  obtain ⟨ha,hp⟩ := whittaker_origin_axis E τ L
  exact whittakerSlice_continuous (continuousClasses Ω) (continuousClasses_reps Ω)
    T hT axis vol (fun b x y => (add_assoc (algebraMap F U b) x y).symm)
    hm hn ha hp W (fun _ => rfl)

open scoped InnerProductSpace

/-- Fix both finite blocks. For each smooth vector, it suffices to
realize the corresponding L² class by a continuous lift to the group.
There is no assumed continuity in the parameter of these lifts. -/
theorem whittakerLinear_archLift
    {X : InfinitePlace F → Type}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, InnerProductSpace ℂ (X i)]
    {c : ℂ} (P : (∀ i, X i) → Lp ℂ 2 Ω)
    (pair : ∀ x y, ⟪P x,P y⟫_ℂ = c * ∏ k, ⟪x k,y k⟫_ℂ)
    (x : ∀ k, X k) (i : InfinitePlace F) (j : Z →ₗ[ℂ] X i) (hj : Continuous j)
    (f : Z → TraceGroup F → ℂ) (hf : ∀ z, Continuous (f z))
    (he : ∀ z, (fun g => P (Function.update x i (j z)) (leftProjection Λ g))
      =ᵐ[m.prod (Measure.pi ν)] f z) :
    ∃ T : Z →ₗ[ℂ] continuousClasses Ω, Continuous T ∧
      (∀ z, (T z).val = P (Function.update x i (j z))) ∧
      (∀ z g, evaluation (continuousClasses Ω) (continuousClasses_reps Ω)
        (leftProjection Λ g) (T z) = f z g) ∧
      Continuous ((W).comp T) ∧
      ∀ z, W (T z) = ∫ b in s, conj (ψ b) * f z (axisUnipotent b) ∂μ := by
  have hv (z : Z) : P (Function.update x i (j z)) ∈ continuousClasses Ω :=
    (leftLift_iff Λ (m.prod (Measure.pi ν)) _).mpr ⟨f z,hf z,he z⟩
  let T := archInsertion P pair x i j (continuousClasses Ω) hv
  have hT : Continuous T := archInsertion_cont P pair x i j (continuousClasses Ω) hv hj
  have heval (z : Z) (g : TraceGroup F) :
      evaluation (continuousClasses Ω) (continuousClasses_reps Ω)
        (leftProjection Λ g) (T z) = f z g :=
    leftLift_evaluation Λ (m.prod (Measure.pi ν)) (continuousClasses Ω)
      (continuousClasses_reps Ω) (T z) (f z) (hf z) (he z) g
  refine ⟨T,hT,fun _ => rfl,heval,
    whittakerLinear_smooth v E τ L hc hbad ψ hpψ productψ μ s axis vol m ν T hT,?_⟩
  intro z
  change (∫ b in s, conj (ψ b) * evaluation (continuousClasses Ω) (continuousClasses_reps Ω)
    (leftProjection Λ (axisUnipotent b * 1)) (T z) ∂μ) = _
  simp only [mul_one,heval]

end QuadraticTwists.Hilbert.Hecke
