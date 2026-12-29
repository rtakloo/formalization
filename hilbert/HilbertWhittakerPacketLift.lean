import HilbertWhittakerSmooth
import HilbertWhittakerAction
import HilbertPacketModel

/-! §24. The real action on a packet and the continuous Whittaker
slice with both finite blocks fixed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace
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

variable (m : Measure (FinitePGL F)) (ν : InfinitePlace F → Measure RealPGL)
    [m.IsHaarMeasure] [∀ j, (ν j).IsHaarMeasure]
    {Z : Type} [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
    [IsTopologicalAddGroup Z] [ContinuousSMul ℂ Z] [FirstCountableTopology Z] [BaireSpace Z]

local notation "Ω" => traceVolume m ν
local notation "W" => whittakerLinear v E τ L hc hbad ψ hpψ productψ μ s axis vol Ω


variable {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {r : Places S K → ℕ} {x : ι → Places S K → ℝ} {n : InfinitePlace F → ℕ}
    (P : PacketModel E τ L component l r x ν n H)
    (i : l) (u : BadVectors E τ L component i.val)
    (b : ∀ j, (P.good i j).X) (c : ∀ j, (P.arch i j).X)
    (k : InfinitePlace F) (j : Z →ₗ[ℂ] (P.arch i k).X)

theorem packetArch_lift (A : H →ₗᵢ[ℂ] Lp ℂ 2 Ω) (hj : Continuous j)
    (f : Z → TraceGroup F → ℂ) (hf : ∀ z, Continuous (f z))
    (he : ∀ z, (fun g => A (P.pure i u b (Function.update c k (j z))) (leftProjection Λ g))
      =ᵐ[m.prod (Measure.pi ν)] f z) :
    ∃ T : Z →ₗ[ℂ] continuousClasses Ω,
      (∀ z, Subtype.val (T z) = A (P.pure i u b (Function.update c k (j z)))) ∧
      (∀ R : Z →ₗ[ℂ] continuousClasses Ω,
        (∀ z, Subtype.val (R z) = A (P.pure i u b (Function.update c k (j z)))) → R = T) ∧
      Continuous T ∧ Continuous ((W).comp T) ∧
      (∀ z g, evaluation (continuousClasses Ω) (continuousClasses_reps Ω)
        (leftProjection Λ g) (T z) = f z g) ∧
      ∀ z, W (T z) = ∫ t in s, conj (ψ t) * f z (axisUnipotent t) ∂μ := by
  obtain ⟨T,hT,hval,hev,hw,hi⟩ := whittakerLinear_archLift v E τ L hc hbad ψ hpψ productψ
    μ s axis vol m ν (X:=fun a => (P.arch i a).X)
    (c:=(∏ w, ⟪u w,u w⟫_ℂ) * ∏ a, ⟪b a,b a⟫_ℂ)
    (fun y => A (P.pure i u b y))
    (fun y z => (A.inner_map_map _ _).trans (P.pair i u b y u b z)) c k j hj f hf he
  refine ⟨T,hval,?_,hT,hw,hev,hi⟩
  intro R hR
  exact LinearMap.ext fun z => Subtype.ext ((hR z).trans (hval z).symm)

end QuadraticTwists.Hilbert.Hecke
