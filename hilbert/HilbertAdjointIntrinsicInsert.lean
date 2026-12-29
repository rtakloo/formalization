import HilbertAdjointIntrinsicNorm
import HilbertHarmonicIndexedRay
import HilbertHarmonicCoefficientChoice
import HilbertHarmonicCarrierPatch

/-! §29, lines 6753–6767. Compare two independently selected
unit vectors using a single intrinsic Rankin completion. -/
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
set_option maxHeartbeats 2000000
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


local notation "Γ" => MonoidHom.range (diagonalPGL F)
variable (a : ℕ → ι → Finset (FinitePlace F) → ℂ)
  (hm : ∀ j, m j (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
  (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) = differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w)
  (sep : ∀ k i j, j ≠ i → ∀ y ∈ block k i, ∀ z ∈ block k j, ⟪y,z⟫_ℂ = 0)
  (g : ∀ w : FinitePlace F, w ∉ E → AdjointGoodData w)
  (k : ℕ) (i : ι) (same : ∀ w hw, (g w hw).α = α k i w)

omit [ξ.IsAddHaarMeasure] [ξ.Regular] in
include v hm hμ sep same in
theorem adjoint_insert_endpoint
    (U : Finset P) (hu : E ⊆ U) (B : ∀ w, SpectralTest (N w).D (N w).h)
    (L : ι → ℂ → ℂ) (φ : FV) (Z : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : FR)
    (packet : harmonicRayPacket η ξ s N h α x W block a B U k L i φ Z R)
    (mv : harmonicIndexedRay E ξ s N h α η₁ κ m μ B U k i φ Z R) :
    ∃ J, adjointRayValue E (fun w => adjointTraceSq (α k i w)) J ∧
      adjointEndpointNorm E g C₀ (fun _ => Real.pi) (wt k) J U hu mixedTraceChar dF
        (fun w _ => N w) (fun w _ => x w i) (a k i U) := by
  obtain ⟨G,_,_,β,M,hg,hβ,matchA,ray,hol,ct,_⟩ := id mv
  let J := M 1 * adjointDeletion E β 1
  have val : adjointRayValue E (fun w => adjointTraceSq (α k i w)) J := by
    refine ⟨adjointNormParam E G,β,M,?_,hβ,matchA,ray,hol,ct,rfl⟩
    intro w hw
    rw [adjointNormParam,dif_pos hw]
    exact ⟨(G w hw).ha,hg w hw⟩
  obtain ⟨_,z,occZ,lawZ⟩ := harmonic_ray_complete E η ξ s N h α x η₁ κ W block m μ a
    B U k i L φ Z R J (fun _ hz => adjoint_ray_value_unique E hz val)
    packet.1 packet.2.1 packet.2.2 mv
  have norm := ((harmonic_carrier_law E η v ξ s N x h α block (fun _ _ _ => z)
    η₁ κ m μ hm hμ U hu k i L g same J).mp lawZ).2.1
  refine ⟨J,val,?_⟩
  rw [adjoint_endpoint_finite] at norm ⊢
  rw [harmonic_coefficient_unique η ξ s N x h α W block sep packet.1 occZ]
  exact norm

local notation "K₀" => idealClassResidue F

/-- A selected vector and its Michel–Venkatesh comparison, with
the same full exceptional determinants as the global completion. -/
def adjointInsertionLaw (D : P → ℂ → ℂ) (r : ℂ) (U : Finset P) : Prop :=
  ∃ (B : ∀ w, SpectralTest (N w).D (N w).h) (L : ι → ℂ → ℂ)
    (φ : FV) (Z : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : FR) (v₀ : V),
    harmonicRayPacket η ξ s N h α x W block a B U k L i φ Z R ∧
      (let T := fun w (_ : w ∈ U) => { N w with B := B w }
      (↑(∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₁) : ℂ) =
        2 * adjointCompleteZeta F 2 * ↑(Real.sqrt (absDiscWW F)) / ↑K₀ *
        (r / ↑K₀) *
        (∏ v, (↑(∫ y : ℝˣ, ‖(if v = v₀ then ttLineCoefficient U T ξ s φ else 1) *
            R v (mellinDiag y.val y.ne_zero)‖^2 ∂m v) : ℂ) /
          ((Complex.Gammaℝ 1 / Complex.Gammaℝ 2) *
          (Complex.Gammaℝ (1+1) * Complex.Gammaℂ (1+↑(2*h k v-1+1:ℕ)-1)))) *
        (∏' w, adjointSelectedRatio w (Z w) (if w ∈ E then (1-(Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹) /
          D w (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹
          else adjointEulerFactor w (adjointNormParam E g w) 1) (μ w)))
 
omit [ξ.IsAddHaarMeasure] [ξ.Regular] in
include v hm hμ sep same in
theorem adjoint_intrinsic_insert
    (U : Finset P) (hu : E ⊆ U) (w : P) (hw : w ∉ U)
    (scale : ℝ) (hs : scale ≠ 0)
    (D : P → ℂ → ℂ)
    (models : adjointDetModels E (fun w z => D w (adjointPrimePower w z)))
    (L : ℂ → ℂ) (c : ℂ) (hmer : MeromorphicAt L 1)
    (ho : hmer.order = ((-1 : ℤ) : WithTop ℤ))
    (matchL : ∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
      L z = Complex.exp (c*z) * ((∏' w : P, if w ∈ E then (D w (adjointPrimePower w z))⁻¹
          else (1-adjointPrimePower w z)⁻¹ * adjointEulerFactor w (adjointNormParam E g w) z) *
          (Complex.Gammaℝ z ^ Fintype.card V *
            adjointGammaFactor (fun v => 2*h k v-1+1) z)))
    (base : adjointInsertionLaw E η ξ s N h α x η₁ W block m μ a g k i D
      (limUnder (𝓝[≠] (1 : ℂ)) (fun z => (z-1)*L z) / Complex.exp c) U)
    (added : adjointInsertionLaw E η ξ s N h α x η₁ W block m μ a g k i D
      (limUnder (𝓝[≠] (1 : ℂ)) (fun z => (z-1)*L z) / Complex.exp c) (insert w U)) :
    let A := adjointNormLocal E g (fun _ => 1) w
    let b := fun T => ‖a k i T‖^2
    (∃ J, adjointRayValue E (fun u => adjointTraceSq (α k i u)) J) ∧
    b (insert w U) = b U * (adjointZetaOne w * (A / adjointZetaTwo w)) ∧
    (∏ u ∈ insert w U, adjointZetaOne u) = adjointZetaOne w * (∏ u ∈ U, adjointZetaOne u) ∧
    adjointMass b scale (insert w U) / adjointMass b scale U = A / adjointZetaTwo w := by
  intro A b
  obtain ⟨_,_,_,_,applyMV⟩ := adjoint_intrinsic_norm E g ξ s N h α η₁ m μ k i
    (fun u hu' => by rw [same]) D models L c hmer ho matchL
  have endpoint (T : Finset P) (ht : E ⊆ T)
      (data : adjointInsertionLaw E η ξ s N h α x η₁ W block m μ a g k i D
        (limUnder (𝓝[≠] (1 : ℂ)) (fun z => (z-1)*L z) / Complex.exp c) T) :
      ∃ J, adjointRayValue E (fun u => adjointTraceSq (α k i u)) J ∧
      adjointEndpointNorm E g (adjointMVConstant η₀ η₁ (adjointCompleteTwo F) K₀) (fun _ => Real.pi) (wt k) J T ht mixedTraceChar dF
        (fun u _ => N u) (fun u _ => x u i) (a k i T) := by
    obtain ⟨B,L',φ,Z,R,v₀,packet,mv⟩ := data
    exact adjoint_insert_endpoint E η v ξ s N h α x η₁ K₀ W block m μ a hm hμ sep g k i same
      T ht B L' φ Z R packet (applyMV B T φ Z R v₀ mv)
  obtain ⟨J,j,r⟩ := endpoint U hu base
  obtain ⟨J',j',r'⟩ := endpoint (insert w U) (hu.trans (subset_insert _ _)) added
  have eq := adjoint_ray_value_unique E j' j
  subst J'
  rw [adjoint_endpoint_finite] at r r'
  have ne : w ∉ E := fun he => hw (hu he)
  let C := adjointMVConstant η₀ η₁ (adjointCompleteTwo F) K₀ *
    (J.re * (∏ u, adjointRealAtOne (wt k u))) *
    (∏ u, (∫ y : ℝˣ, ‖lowestWhittaker ((wt k u+1)/2) y.val‖^2 ∂mixedRealUnitsMeasure) /
      (Real.pi * adjointRealAtOne (wt k u)))
  let A' := adjointNormLocal E g (fun _ => 1)
  have form (T : Finset P) (e : C * b T = ∏ u ∈ T, adjointNormFactor A' u) :
      1 = C * b T * ∏ u ∈ T, (adjointNormFactor A' u)⁻¹ := by
    rw [e, prod_inv_distrib, mul_inv_cancel₀ (prod_ne_zero_iff.mpr
      (fun u _ => (adjoint_edge_factor_pos E g u).ne'))]
  have data := adjoint_norm_local_value E g (fun _ => 1) w ne
  obtain ⟨old,new⟩ := adjoint_common_norm U w hw (g w ne) (N w) (x w i) A'
    data C (b U) (b (insert w U)) (form _ r) (form _ r')
  have pair := adjoint_enlarge w U hw (g w ne) (N w) (x w i) A data _ _ _ scale
    J.re (adjointDeletedTwo U) hs old new
  exact ⟨⟨J,j⟩, pair.1, pair.2.1, pair.2.2.2.2.1⟩

end QuadraticTwists.Hilbert.Hecke
