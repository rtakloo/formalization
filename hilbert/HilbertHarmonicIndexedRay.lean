import HilbertHarmonicIndexedVector
import HilbertAdjointRayUnique

/-! §29, lines 6731–6748 and 6920–6958. Choose the adjoint values
before the endpoints. The completed Michel–Venkatesh formula is an
external input on the selected vectors. Every endpoint supplies its
own Euler ray, also on the exceptional indices of the lift. -/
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
set_option maxHeartbeats 3000000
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
local notation "I" => Ideal (𝓞 F)
local notation "S₀" => mixedPrimeSet E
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
local notation "η₀" => Measure.prod (finitePGLHaar F) (Measure.pi η)
local notation "dF" => localExponent (differentIdeal ℤ (𝓞 F))
local notation "wt" => fun k j => 2*h k j-1
variable (η₁ : Measure (TraceGroup F)) [η₁.IsHaarMeasure] (κ : ℝ)
local notation "C₀" => adjointMVConstant η₀ η₁ (adjointCompleteTwo F) κ
variable (W : ℕ → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (block : ℕ → ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (m : InfinitePlace F → Measure ℝˣ) [∀ j, (m j).IsHaarMeasure]
    (μ : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
local notation "occ" => harmonicCoefficientAt η ξ s N x h α W block
local notation "law" => harmonicCarrierCompleted E η ξ s N x h α block
local notation "FV" => TraceQuotient F → ℂ
local notation "FR" => V → RealPGL → ℂ

/-- External normalization at one specific indexed vector. The value
in the completed formula is the deleted value of the given full ray.
There is no prescribed value, lift or exceptional set here. -/
def harmonicIndexedRay (B : ∀ w, SpectralTest (N w).D (N w).h)
    (U : Finset P) (k : ℕ) (i : ι) (φ : FV) (Z : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : FR) : Prop :=
  ∃ (G : ∀ w : P, w ∉ E → AdjointGoodData w) (v₀ : V) (b : P → ℂ)
    (β : P × Fin 3 → ℂ) (L : ℂ → ℂ),
    (∀ w hw, adjointTraceSq (G w hw).α = adjointTraceSq (α k i w)) ∧
    (∀ j, j.1 ∈ E → ‖β j‖ ≤ 1) ∧ adjointTripleMatch E (adjointNormParam E G) β ∧
    adjointFullRay β L ∧ DifferentiableOn ℂ L {z | 1 < z.re} ∧ ContinuousAt L 1 ∧
    adjointEndpointCompleted E U (fun w _ => { N w with B := B w })
      G ξ s φ (wt k) η₁ κ m μ v₀ (L 1 * adjointDeletion E β 1) b Z R

local notation "externalMV" => harmonicIndexedRay E ξ s N h α η₁ κ m μ

omit [ξ.IsAddHaarMeasure] [ξ.Regular] [η₁.IsHaarMeasure] [∀ j, (m j).IsHaarMeasure]
  [∀ w, (μ w).IsHaarMeasure] in
theorem harmonic_ray_complete (a : ℕ → ι → Finset P → ℂ)
    (B : ∀ w, SpectralTest (N w).D (N w).h) (U : Finset P) (k : ℕ) (i : ι)
    (D' : ι → ℂ → ℂ) (φ : FV) (Z : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : FR) (J : ℂ)
    (unique : ∀ z, adjointRayValue E (fun w => adjointTraceSq (α k i w)) z → z = J)
    (chosen : occ k i U (a k i U))
    (vec : harmonicCarrierVector η ξ s N x h α a U B k i D' φ Z R)
    (mem : ∃ f : block k i, ⇑f.val =ᵐ[traceVolume (finitePGLHaar F) η] φ)
    (mv : externalMV B U k i φ Z R) :
    adjointRayValue E (fun w => adjointTraceSq (α k i w)) J ∧
    ∃ z, occ k i U z ∧ law (fun _ _ _ => z) η₁ κ m μ U k i D' J := by
  obtain ⟨G,v₀,b,β,L,hg,hβ,matchA,ray,hol,ct,eq⟩ := mv
  have val : adjointRayValue E (fun w => adjointTraceSq (α k i w))
      (L 1 * adjointDeletion E β 1) := by
    refine ⟨adjointNormParam E G,β,L,?_,hβ,matchA,ray,hol,ct,rfl⟩
    intro w hw
    rw [adjointNormParam,dif_pos hw]
    exact ⟨(G w hw).ha,hg w hw⟩
  rw [← unique _ val]
  obtain ⟨cont,sel,unit,coef,fac⟩ := vec
  exact ⟨val,a k i U,chosen,B,φ,Z,R,G,v₀,b,⟨cont,sel,unit,coef,fac⟩,mem,hg,eq⟩

/-- The scalar occurs at this deletion set. The continuous unit vector
represents the specified summand and realizes its squared norm. -/
def harmonicRayPacket (a : ℕ → ι → Finset P → ℂ)
    (B : ∀ w, SpectralTest (N w).D (N w).h) (U : Finset P) (k : ℕ)
    (D' : ι → ℂ → ℂ) (i : ι) (φ : FV) (Z : ∀ w : P, LocalPGL (fieldAt w) → ℂ)
    (R : FR) : Prop :=
  occ k i U (a k i U) ∧ harmonicCarrierVector η ξ s N x h α a U B k i D' φ Z R ∧
    ∃ f : block k i, ⇑f.val =ᵐ[traceVolume (finitePGLHaar F) η] φ

local notation "row" => harmonicRayPacket η ξ s N h α x W block
local notation "Input" => ι → ℂ → ℂ

omit [η₁.IsHaarMeasure] [∀ j, (m j).IsHaarMeasure] [∀ w, (μ w).IsHaarMeasure] in
include v cover axis ha in
theorem harmonic_indexed_rays
    (bound : adjointCarrierBound E l r adm (fun w i => (D w).label (x w i)) tw s₀)
    (L₁ : ℝ → ℕ → ι → ℂ → ℂ)
    (sep : ∀ k i j, j ≠ i → ∀ y ∈ block k i, ∀ z ∈ block k j, ⟪y,z⟫_ℂ = 0)
    (raw : ∀ B, ∀ᶠ k in atTop, harmonicBaseRaw E η ξ N x h α W block D hh adm L₀ B k)
    (enlarged : ∀ᶠ R in atTop, ∀ B, ∀ᶠ k in atTop,
      harmonicBaseRaw (adjointCutoff E R) η ξ N x h α W block D hh adm (L₁ R) B k)
    {Λ : Type} (level : P → ℝ) (cuspidal : Λ → Prop) (central : Λ → ℝ → ℂ)
    (conduct : Λ → ℝ) (full : Λ → ℂ → ℂ)
    (reg : ∀ u, cuspidal u → (∀ t : ℝ, 0 < t → central u t = 1) →
      DifferentiableOn ℂ (full u) {z | 1 < z.re} ∧ ContinuousAt (full u) 1)
    (H₀ J₀ : ℝ) :
    ∃ J : ℕ → ι → ℂ,
    (∀ᶠ k in atTop, ∀ p, adjointCarrierLift E level cuspidal central conduct
      full H₀ J₀ (h k) (carrier k) (α k) p →
      adjointCarrierLift E level cuspidal central conduct full H₀ J₀ (h k) (carrier k) (α k) (J k) ∧
      ∃ Y : Finset ι, (Y.card:ℝ) ≤ H₀ ∧ ∀ i ∈ carrier k \ Y, p i = J k i ∧
        adjointRayValue E (fun w => adjointTraceSq (α k i w)) (J k i)) ∧
    ∃ (a : ℕ → ι → Finset P → ℂ) (B : ∀ w, SpectralTest (N w).D (N w).h)
      (φ : Finset P → ℕ → Input → ι → FV)
      (Z : Finset P → ℕ → Input → ι → ∀ w : P, LocalPGL (fieldAt w) → ℂ)
      (R : Finset P → ℕ → Input → ι → FR),
      let ready := fun U k L i => row a B U k L i (φ U k L i) (Z U k L i) (R U k L i)
      let mv := fun U k L i => externalMV B U k i (φ U k L i) (Z U k L i) (R U k L i)
      (∀ᶠ k in atTop, ∀ i ∈ carrier k, ready E k (L₀ k) i) ∧
      (∀ᶠ t in atTop, ∀ᶠ k in atTop, ∀ i ∈ carrier k, ready (adjointCutoff E t) k (L₁ t k) i) ∧
      ((∀ᶠ k in atTop, ∀ i ∈ carrier k, mv E k (L₀ k) i) →
        (∀ᶠ k in atTop, ∀ i ∈ carrier k, adjointRayValue E (fun w =>
          adjointTraceSq (α k i w)) (J k i)) ∧
        (∀ᶠ k in atTop, ∀ i ∈ carrier k, ∃ z, occ k i E z ∧
          law (fun _ _ _ => z) η₁ κ m μ E k i (L₀ k) (J k i))) ∧
      ((∀ᶠ t in atTop, ∀ᶠ k in atTop, ∀ i ∈ carrier k, mv (adjointCutoff E t) k (L₁ t k) i) →
        ∀ᶠ t in atTop, ∀ᶠ k in atTop, ∀ i ∈ carrier k,
          let U := adjointCutoff E t
          ∃ z, occ k i U z ∧ law (fun _ _ _ => z) η₁ κ m μ U k i (L₁ t k) (J k i)) := by
  obtain ⟨a,sel,zero,_,large,base,_⟩ := harmonic_joint_shells E η v cover ξ s axis ha
    N x h α W block D hh adm L₀ sep L₁ raw enlarged
  obtain ⟨_,_,small,big,_⟩ := adjoint_carrier_active E η v cover ξ s axis ha N D x h hh α
    W block adm a l r tw s₀ bound sel zero L₀ L₁ large base
  obtain ⟨B,_,first,last⟩ := harmonic_indexed_endpoints E η v cover ξ s axis ha N x h α
    W block D hh adm L₀ sep a sel l r tw s₀ bound L₁ raw enlarged
  have units : ∀ᶠ k in atTop, ∀ i ∈ carrier k, ∀ w ∉ E, ‖(α k i w:ℂ)‖ = 1 := by
    filter_upwards [small] with k hk
    intro i hi
    obtain ⟨_,_,_,_,_,_,u⟩ := hk.2 i hi
    exact u
  choose! J unique transfer using fun k (hu : ∀ i ∈ carrier k, ∀ w ∉ E, ‖(α k i w:ℂ)‖ = 1) =>
    adjoint_ray_carrier E (carrier k) level cuspidal central conduct full H₀ J₀ (h k) (α k) hu reg
  refine ⟨J,units.mono fun k hu => transfer k hu,?_⟩
  choose! φ Z R useRow using fun U k L i
      (ex : ∃ f z r, row a B U k L i f z r) => ex
  refine ⟨a,B,φ,Z,R,?_⟩
  intro ready mv
  have sm : ∀ᶠ k in atTop, ∀ i ∈ carrier k, ready E k (L₀ k) i := by
    filter_upwards [small,first] with k sh hh'
    obtain ⟨f,hf⟩ := hh'
    intro i hi
    obtain ⟨z,r,vec⟩ := hf i hi
    exact useRow E k (L₀ k) i ⟨f i,z,r,(sh.2 i hi).2.2.1,vec⟩
  have bg : ∀ᶠ t in atTop, ∀ᶠ k in atTop, ∀ i ∈ carrier k,
      ready (adjointCutoff E t) k (L₁ t k) i := by
    filter_upwards [big,last] with t ht hb
    filter_upwards [ht,hb] with k sh hh'
    obtain ⟨f,hf⟩ := hh'
    intro i hi
    obtain ⟨z,r,vec⟩ := hf i hi
    exact useRow _ k (L₁ t k) i ⟨f i,z,r,(sh.2 i hi).2.2.1,vec⟩
  have applyMV (U k L i) (hu : ∀ j ∈ carrier k, ∀ w ∉ E, ‖(α k j w:ℂ)‖ = 1)
      (hv : ready U k L i) (ext : mv U k L i) :=
    harmonic_ray_complete E η ξ s N h α x η₁ κ W block m μ a B U k i L
      (φ U k L i) (Z U k L i) (R U k L i) (J k i) (unique k hu i) hv.1 hv.2.1 hv.2.2 ext
  refine ⟨sm,bg,?_,?_⟩
  · intro hs
    constructor
    · filter_upwards [sm,units,hs] with k hk hu hm
      exact fun i hi => (applyMV E k (L₀ k) i hu (hk i hi) (hm i hi)).1
    filter_upwards [sm,units,hs] with k hk hu hm
    exact fun i hi => (applyMV E k (L₀ k) i hu (hk i hi) (hm i hi)).2
  intro hb
  filter_upwards [bg,hb] with t ht hs
  filter_upwards [ht,units,hs] with k hk hu hm
  exact fun i hi => (applyMV (adjointCutoff E t) k (L₁ t k) i hu (hk i hi) (hm i hi)).2

end QuadraticTwists.Hilbert.Hecke
