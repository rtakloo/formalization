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
set_option maxHeartbeats 250000

section RealAction
variable {F ι H : Type} [Field F] [NumberField F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {r : Places S K → ℕ} {x : ι → Places S K → ℝ}
    {ν : InfinitePlace F → Measure RealPGL} {n : InfinitePlace F → ℕ}
    (P : PacketModel E τ L component l r x ν n H)
    (i : l) (u : BadVectors E τ L component i.val)
    (b : ∀ j, (P.good i j).X) (c : ∀ j, (P.arch i j).X)

theorem packetArch_one (k : InfinitePlace F) (d : (P.arch i k).X) :
    (P.arch i k).ρ 1 d = d := by
  apply ((P.arch i k).ρ 1).injective
  rw [← (P.arch i k).data.rep,one_mul]

theorem packetArch_action (g : InfinitePlace F → RealPGL) :
    P.ρ (1,g) (P.pure i u b c) = P.pure i u b (fun j => (P.arch i j).ρ (g j) (c j)) := by
  have ht : finiteTruncate (packetPlaces E S K) 1 = 1 := by
    apply Subtype.ext
    funext w
    change (if w ∈ packetPlaces E S K then (1 : LocalPGL (fieldAt w)) else 1) = 1
    exact ite_self _
  have ho (a : H) : P.ρ 1 a = a := by
    apply (P.ρ 1).injective
    rw [← P.rep,one_mul]
  let y := fun j => (P.arch i j).ρ (g j) (c j)
  have hy : (fun j => (P.arch i j).ρ 1 (y j)) = y := funext fun j => packetArch_one P i j _
  have h := P.action i u b c (1,g)
  have h' := P.action i u b y (1,1)
  simp only [ht,Pi.one_apply] at h h'
  rw [show ((1,1) : TraceGroup F) = 1 from rfl,ho,hy] at h'
  exact h.trans h'.symm

theorem packetArch_single (k : InfinitePlace F) (d : (P.arch i k).X) (g : RealPGL) :
    P.ρ (1,Pi.mulSingle k g) (P.pure i u b (Function.update c k d)) =
      P.pure i u b (Function.update c k ((P.arch i k).ρ g d)) := by
  rw [packetArch_action]
  apply congrArg (P.pure i u b)
  funext j
  by_cases hj : j = k
  · subst j
    simp only [Pi.mulSingle_eq_same,Function.update_self]
  rw [Pi.mulSingle_eq_of_ne hj,Function.update_of_ne hj,Function.update_of_ne hj,
    packetArch_one]
end RealAction
end QuadraticTwists.Hilbert.Hecke

namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "U" => AdeleRing (𝓞 F) F

/-- A real argument supported only at v in the additive adeles. -/
def realPlaceArgument (v : InfinitePlace F) (t : ℝ) : U :=
  (fun k => (archCoord k).symm ((Pi.single v t : InfinitePlace F → ℝ) k),0)

theorem realPlace_character (ψ : U → ℂ) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (hψ : ψ 0 = 1)
    (hp : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) * ∏ j, charOne (archCoord j (y.1 j)))
    (v : InfinitePlace F) (t : ℝ) : ψ (realPlaceArgument v t) = charOne t := by
  have hz : (∏ᶠ w, τ w 0) = 1 := by
    have h : (∏ᶠ w, τ w 0) * (∏ j : InfinitePlace F, charOne (archCoord j 0)) = 1 :=
      (hp 0).symm.trans hψ
    simpa [charOne] using h
  rw [hp]
  change (∏ᶠ w, τ w 0) * _ = _
  rw [hz,one_mul,prod_eq_single_of_mem v (mem_univ v)]
  · simp [realPlaceArgument]
  intro k _ hk
  simp [realPlaceArgument,Pi.single_eq_of_ne hk,charOne]

theorem realPlace_axis (v : InfinitePlace F) (t : ℝ) :
    axisUnipotent (realPlaceArgument v t) =
      (1,Pi.mulSingle v (localClass (axisUnit t))) := by
  apply Prod.ext
  · have h := congrArg Prod.fst (axisUnipotent_zero (F:=F))
    exact h
  funext k
  change localClass (axisUnit (archCoord k ((realPlaceArgument v t).1 k))) =
    (Pi.mulSingle v (localClass (axisUnit t)) : InfinitePlace F → RealPGL) k
  by_cases hk : k = v
  · subst k
    simp [realPlaceArgument]
  have hz : localClass (axisUnit (archCoord k 0)) = 1 :=
    congrArg (fun g : TraceGroup F => g.2 k) (axisUnipotent_zero (F:=F))
  simpa [realPlaceArgument,Pi.single_eq_of_ne hk,Pi.mulSingle_eq_of_ne hk] using hz

end QuadraticTwists.Hilbert.Hecke

namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable trace_product_haar traceVolume_openPos
  adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
  localMeas localBorel localProper hHaar trace_product_right
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 650000
variable {F : Type} [Field F] [NumberField F] [Countable F] [IsTotallyReal F]
variable (E : Finset (FinitePlace F))
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
variable (m : Measure (FinitePGL F)) (ν : InfinitePlace F → Measure RealPGL)
    [m.IsHaarMeasure] [∀ j, (ν j).IsHaarMeasure]
    {Z : Type} [AddCommGroup Z] [Module ℂ Z]
local notation "Ω" => traceVolume m ν

variable {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {r : Places S K → ℕ} {x : ι → Places S K → ℝ} {n : InfinitePlace F → ℕ}
    (P : PacketModel E τ L component l r x ν n H)
    (i : l) (u : BadVectors E τ L component i.val)
    (b : ∀ j, (P.good i j).X) (c : ∀ j, (P.arch i j).X)
    (k : InfinitePlace F) (j : Z →ₗ[ℂ] (P.arch i k).X)

theorem packetArch_intertwine (A : H →ₗᵢ[ℂ] Lp ℂ 2 Ω)
    (hr : ∀ g u, A (P.ρ g u) = traceRight m ν g (A u))
    (a : ℝ → Z →ₗ[ℂ] Z)
    (ha : ∀ t z, j (a t z) = (P.arch i k).ρ (localClass (axisUnit t)) (j z))
    (T : Z →ₗ[ℂ] continuousClasses Ω)
    (ht : ∀ z : Z, Subtype.val (T z) = A (P.pure i u b (Function.update c k (j z))))
    (t : ℝ) (z : Z) :
    T (a t z) = continuousRight m ν (axisUnipotent (realPlaceArgument k t)) (T z) := by
  apply Subtype.ext
  rw [continuousRight_val,ht,ht,ha,realPlace_axis,← hr,packetArch_single]

end QuadraticTwists.Hilbert.Hecke
