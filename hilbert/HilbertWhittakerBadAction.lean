import HilbertWhittakerFiniteAxis
import HilbertWhittakerPacketSlice

/-! §24. Restrict the packet action to a single exceptional place.
Use the original unipotent prior to any shift by the different. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] realPGLMeas realPGLBorel
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

theorem packetBad_one (D : TestDual) (σ : D.Ω) (z : D.X σ) :
    D.ρ σ 1 z = z := by
  apply (D.ρ σ 1).injective
  rw [← D.rep,one_mul]

section BadAction
variable {F ι H : Type} [Field F] [NumberField F] [IsTotallyReal F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {r : Places S K → ℕ} {x : ι → Places S K → ℝ}
    {ν : InfinitePlace F → Measure RealPGL} {n : InfinitePlace F → ℕ}
    (P : PacketModel E τ L component l r x ν n H)
    (i : l) (u : BadVectors E τ L component i.val)
    (b : ∀ j, (P.good i j).X) (c : ∀ j, (P.arch i j).X)

variable (w : E) (bad : ∀ v ∈ E, v.maximalIdeal.asIdeal ∈ S)

include bad in
theorem packetBad_single (z : (L w.val w.property).D.X (component w.val w.property i.val)) (y : fieldAt w.val) :
    P.ρ (axisUnipotent (singlePlace w.val y)) (P.pure i (Function.update u w z) b c) =
      P.pure i (Function.update u w ((L w.val w.property).D.ρ (component w.val w.property i.val) ((L w.val w.property).P.N y) z)) b c := by
  let g := axisUnipotent (singlePlace w.val y)
  have hm : w.val ∈ packetPlaces E S K := mem_union_left _ w.property
  have h := P.action i (Function.update u w z) b c g
  rw [show finiteTruncate (packetPlaces E S K) g.1 = g.1 from
    finitePlace_axis_truncate w.val y _ hm] at h
  refine h.trans ?_
  congr 1
  · funext v
    by_cases hv : v = w
    · subst v
      simp only [Function.update_self,g,finitePlace_axis_same,originalEquiv_unipotent]
    have hn : v.val ≠ w.val := fun he => hv (Subtype.ext he)
    simp only [g,Function.update_of_ne hv,finitePlace_axis_other _ _ _ hn,map_one,packetBad_one]
  · funext j
    have hn : goodPlace j ≠ w.val := by
      intro he
      have hc : goodPlace j ∈ E := he.symm ▸ w.property
      exact disjoint_left.mp (good_disjoint E bad K) hc (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
    rw [show g.1 (goodPlace j) = 1 from finitePlace_axis_other _ _ _ hn]
    apply ((P.good i j).ρ 1).injective
    rw [← (P.good i j).rep,one_mul]
  · funext j
    rw [show g.2 = 1 from finitePlace_axis_real _ _,Pi.one_apply,packetArch_one]
end BadAction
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
    (w : E) (j : Z →ₗ[ℂ] (L w.val w.property).D.X (component w.val w.property i.val))

theorem packetBad_intertwine (bad : ∀ v ∈ E, v.maximalIdeal.asIdeal ∈ S)
    (A : H →ₗᵢ[ℂ] Lp ℂ 2 Ω)
    (hr : ∀ g u, A (P.ρ g u) = traceRight m ν g (A u))
    (a : fieldAt w.val → Z →ₗ[ℂ] Z)
    (ha : ∀ t z, j (a t z) = (L w.val w.property).D.ρ (component w.val w.property i.val)
      ((L w.val w.property).P.N t) (j z))
    (T : Z →ₗ[ℂ] continuousClasses Ω)
    (ht : ∀ z : Z, Subtype.val (T z) = A (P.pure i (Function.update u w (j z)) b c))
    (t : fieldAt w.val) (z : Z) :
    T (a t z) = continuousRight m ν (axisUnipotent (singlePlace w.val t)) (T z) := by
  apply Subtype.ext
  rw [continuousRight_val,ht,ht,ha,← hr,packetBad_single P i u b c w bad]

end QuadraticTwists.Hilbert.Hecke
