import HilbertWhittakerFiniteAxis
import HilbertWhittakerSmooth

/-! §24. Algebraic insertion of one smooth exceptional vector
and the integral of its continuous lift. No local topology is needed. -/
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
    {Z : Type} [AddCommGroup Z] [Module ℂ Z]
local notation "Ω" => traceVolume m ν
local notation "W" => whittakerLinear v E τ L hc hbad ψ hpψ productψ μ s axis vol Ω


variable {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {r : Places S K → ℕ} {x : ι → Places S K → ℝ} {n : InfinitePlace F → ℕ}
    (P : PacketModel E τ L component l r x ν n H)
    (i : l) (u : BadVectors E τ L component i.val)
    (b : ∀ j, (P.good i j).X) (c : ∀ j, (P.arch i j).X)
    (w : E) (j : Z →ₗ[ℂ] (L w.val w.property).D.X (component w.val w.property i.val))

theorem packetBad_lift (A : H →ₗᵢ[ℂ] Lp ℂ 2 Ω)
    (f : Z → TraceGroup F → ℂ) (hf : ∀ z, Continuous (f z))
    (he : ∀ z, (fun g => A (P.pure i (Function.update u w (j z)) b c) (leftProjection Λ g))
      =ᵐ[m.prod (Measure.pi ν)] f z) :
    ∃ T : Z →ₗ[ℂ] continuousClasses Ω,
      (∀ z, Subtype.val (T z) = A (P.pure i (Function.update u w (j z)) b c)) ∧
      (∀ z g, evaluation (continuousClasses Ω) (continuousClasses_reps Ω)
        (leftProjection Λ g) (T z) = f z g) ∧
      ∀ z, W (T z) = ∫ t in s, conj (ψ t) * f z (axisUnipotent t) ∂μ := by
  let Q := fun d : BadVectors E τ L component i.val => A (P.pure i d b c)
  let C := (∏ k, ⟪b k,b k⟫_ℂ) * ∏ k, ⟪c k,c k⟫_ℂ
  have pair (d e : BadVectors E τ L component i.val) :
      ⟪Q d,Q e⟫_ℂ = C * ∏ k, ⟪d k,e k⟫_ℂ := by
    dsimp only [Q,C]
    rw [A.inner_map_map,P.pair,mul_assoc,mul_comm]
  have hv (z : Z) : Q (Function.update u w (j z)) ∈ continuousClasses Ω :=
    (leftLift_iff Λ (m.prod (Measure.pi ν)) _).mpr ⟨f z,hf z,he z⟩
  let T := archInsertion
    (X:=fun k : E => (L k.val k.property).D.X (component k.val k.property i.val))
    Q pair u w j (continuousClasses Ω) hv
  have hev (z : Z) (g : TraceGroup F) :
      evaluation (continuousClasses Ω) (continuousClasses_reps Ω)
        (leftProjection Λ g) (T z) = f z g :=
    leftLift_evaluation Λ (m.prod (Measure.pi ν)) (continuousClasses Ω)
      (continuousClasses_reps Ω) (T z) (f z) (hf z) (he z) g
  refine ⟨T,fun _ => rfl,hev,?_⟩
  intro z
  change (∫ t in s, conj (ψ t) * evaluation (continuousClasses Ω) (continuousClasses_reps Ω)
    (leftProjection Λ (axisUnipotent t * 1)) (T z) ∂μ) = _
  simp only [mul_one,hev]

end QuadraticTwists.Hilbert.Hecke
