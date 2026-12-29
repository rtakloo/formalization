import HilbertHarmonicOccurrenceTransfer

/-! §29, lines 6758–6769. Pair the base and enlarged packets using a
single completed norm witness at each shell. The exceptional factors
and Rankin residue are fixed before the cutoff. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
open QuadraticTwists.Moments Finset
variable {ι : Type}
variable (E : Finset (FinitePlace F))
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (v : InfinitePlace F)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst axisMeas axisInv hHaar
variable (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
attribute [local instance] trace_product_haar
variable (N : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
    (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (D : ∀ w, MixedFamily w (N w))
    (h : ℕ → InfinitePlace F → ℕ) (hh : ∀ k j, 2 ≤ h k j)
    (α : ℕ → ι → FinitePlace F → ℂˣ)
    (adm : ℕ → ι → Prop)

variable (l r : FinitePlace F → ℕ) (x : ∀ w, ι → (N w).D.Ω)
    (tw : ι → ι) (s₀ : ℕ → Finset ι) (L₀ : ℕ → ι → ℂ → ℂ)
local notation "carrier" => fun k => Finset.image tw (s₀ k)
variable (η₁ : Measure (TraceGroup F)) [η₁.IsHaarMeasure]
variable (W : ℕ → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (block : ℕ → ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (m : InfinitePlace F → Measure ℝˣ) [∀ j, (m j).IsHaarMeasure]
    (μ : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]

/-- The integral is required only for this representative of the occurring
coefficient. The vector and tests may depend on the shell U. -/
def harmonicSelectedSource (pol : P → ℂ → ℂ) (A : ℂ) (U : Finset P) (k : ℕ) (i : ι) : Prop :=
  ∃ (a' : ℕ → ι → Finset P → ℂ) (B' : ∀ w, SpectralTest (N w).D (N w).h)
    (L' : ι → ℂ → ℂ) (ψ : TraceQuotient F → ℂ)
    (Y : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (S : V → RealPGL → ℂ)
    (G : ∀ w : P, w ∉ E → AdjointGoodData w) (v₀ : V),
    harmonicRayPacket η ξ s N h α x W block a' B' U k L' i ψ Y S ∧
    (∀ w hw, (G w hw).α = α k i w) ∧
    adjointEndpointCompleted E U (fun w _ => { N w with B := B' w })
      G ξ s ψ (fun j => 2*h k j-1) η₁ (idealClassResidue F) m μ v₀
      (A / adjointGammaFactor (fun j => 2*h k j-1+1) 1 * ∏ w ∈ E, harmonicDenAtOne pol w)
      (fun w => (harmonicDenAtOne pol w)⁻¹) Y S

variable
  (hm : ∀ j, m j (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
  (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) = differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w)
  (sep : ∀ k i j, j ≠ i → ∀ y ∈ block k i, ∀ z ∈ block k j, ⟪y,z⟫_ℂ = 0)

include v cover axis ha hm hμ sep in
/-- The pair needed for both the signed and unsigned applications. The
analytic inputs and the base occurrence are independent of the cutoff. -/
theorem harmonic_selected_pair
    (bound : adjointCarrierBound E l r adm (fun w i => (D w).label (x w i)) tw s₀)
    (L₁ : ℝ → ℕ → ι → ℂ → ℂ)
    (raw : ∀ B, ∀ᶠ k in atTop, harmonicBaseRaw E η ξ N x h α W block D hh adm L₀ B k)
    (enlarged : ∀ᶠ R in atTop, ∀ B, ∀ᶠ k in atTop,
      harmonicBaseRaw (adjointCutoff E R) η ξ N x h α W block D hh adm (L₁ R) B k)
    (pol : ℕ → ι → P → ℂ → ℂ) (L : ℕ → ι → ℂ → ℂ) (A : ℕ → ι → ℂ)
    (analytic : ∀ᶠ k in atTop, ∀ i ∈ carrier k,
      harmonicIndexedEuler E h α k i (harmonicScalarExtension (pol k i)) (L k i) 0 ∧
      limUnder (𝓝[≠] (1:ℂ)) (fun z => (z-1)*L k i z) / Complex.exp 0 =
        (idealClassResidue F : ℂ) * A k i)
    (first : ∀ᶠ k in atTop, ∀ i ∈ carrier k,
      harmonicSelectedSource E η ξ s N h α x η₁ W block m μ (pol k i) (A k i) E k i)
    (last : ∀ᶠ cut in atTop, ∀ᶠ k in atTop, ∀ i ∈ carrier k,
      harmonicSelectedSource E η ξ s N h α x η₁ W block m μ (pol k i) (A k i)
        (adjointCutoff E cut) k i) :
      ∀ᶠ cut in atTop, ∀ᶠ j in atTop, ∀ i ∈ (s₀ j).image tw,
      ∃ (a : ℕ → ι → Finset (FinitePlace F) → ℂ) (B : ∀ w, SpectralTest (N w).D (N w).h)
        (φ ψ : TraceQuotient F → ℂ)
        (Z₁ Z₂ : ∀ w : FinitePlace F, LocalPGL (fieldAt w) → ℂ)
        (R₁ R₂ : InfinitePlace F → RealPGL → ℂ),
        harmonicRayPacket η ξ s N h α x W block a B E j (L₀ j) i φ Z₁ R₁ ∧
        harmonicRayPacket η ξ s N h α x W block a B (adjointCutoff E cut) j (L₁ cut j) i ψ Z₂ R₂ ∧
        adjointImageModel E ξ s N h α η₁ m μ j i B cut φ ψ Z₁ Z₂ R₁ R₂ := by
  -- No lift family is needed for the packet projection of indexed rays.
  obtain ⟨_,_,a₀,B,φ,Z,R,small,big,_⟩ :=
    harmonic_indexed_rays E η v cover ξ s axis ha N D h hh α adm l r x tw s₀ L₀
      η₁ (idealClassResidue F) W block m μ bound L₁ sep raw enlarged
      (Λ:=Empty) (fun _ => 0) Empty.elim Empty.elim Empty.elim Empty.elim
      (fun u => Empty.elim u) 0 0
  filter_upwards [big,last] with cut hc hs
  filter_upwards [small,hc,analytic,first,hs] with j hb he hj hbase hlarge
  intro t ht
  let U := adjointCutoff E cut
  have p := hb t ht
  have q := he t ht
  refine ⟨a₀,B,φ E j (L₀ j) t,φ U j (L₁ cut j) t,Z E j (L₀ j) t,Z U j (L₁ cut j) t,
    R E j (L₀ j) t,R U j (L₁ cut j) t,p,q,?_⟩
  obtain ⟨eu,res⟩ := hj t ht
  refine harmonic_occurrence_pair E η v ξ s N x h α W block η₁ m μ hm hμ sep
    j t a₀ B cut (pol j t) (L j t) 0 (A j t) eu res ?_ (L₀ j) (L₁ cut j)
    _ _ _ _ _ _ p q
  intro T hT
  have source : harmonicSelectedSource E η ξ s N h α x η₁ W block m μ (pol j t) (A j t) T j t := by
    rcases hT with rfl | rfl
    · exact hbase t ht
    · exact hlarge t ht
  obtain ⟨a',B',L',ψ,Y,S,G,v₀,row,agree,mv⟩ := source
  refine ⟨a',L',row.1,B',ψ,Y,S,G,v₀,fun w => (harmonicDenAtOne (pol j t) w)⁻¹,
    row.2.1,row.2.2,?_,mv⟩
  intro w hw
  rw [agree]

end QuadraticTwists.Hilbert.Hecke
