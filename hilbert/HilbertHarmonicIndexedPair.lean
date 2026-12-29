import HilbertAdjointPairedModel

/-! §29, lines 6920–6958, using the norm comparisons of lines 6753–6767.
The completed object and its residue are fixed before the cutoff. The
two integral formulas apply separately to admissible representatives. -/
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


local notation "K₀" => idealClassResidue F
local notation "C" => adjointMVConstant η₀ η₁ (adjointCompleteTwo F) K₀
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ



def harmonicIndexedEuler (D : P → ℂ → ℂ) (L : ℂ → ℂ) (c : ℂ) : Prop :=
  ∃ hmer : MeromorphicAt L 1,
    (∀ w ∈ E, ∃ (I : Type) (ρ : I → M) (N : M) (g : Mˣ)
      (hi : ∀ i, ∃ j, (↑g⁻¹ : M) * ρ i * (g : M) = ρ j)
      (back : (↑g⁻¹ : M) * N * (g : M) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) • N),
      IsNilpotent N ∧
      (N = 0 → ∃ (S : Mˣ) (d : Fin 2 → ℂ),
        (S : M) * (g : M) * (↑S⁻¹ : M) = Matrix.diagonal d ∧ ∀ i, ‖d i‖ = 1) ∧
      ∀ x : ℂ, D w x = LinearMap.det (LinearMap.id - x •
        adjointFrobeniusOn g _ (adjoint_frobenius_kernel ρ N g hi ⟨_,back⟩))) ∧
    hmer.order = ((-1 : ℤ) : WithTop ℤ) ∧
    (∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
      L z = Complex.exp (c*z) * ((∏' w : P, if w ∈ E then (D w (adjointPrimePower w z))⁻¹
          else (1-adjointPrimePower w z)⁻¹ * adjointEulerFactor w (α k i w) z) *
          (Complex.Gammaℝ z ^ Fintype.card V *
            adjointGammaFactor (fun v => 2*h k v-1+1) z))) 

/-- Only the selected Whittaker data and the unit representative in
the indexed summand enter the external formula. -/
def harmonicImageMV (D : P → ℂ → ℂ) (L : ℂ → ℂ) (c : ℂ)
    (U : Finset P) (F₀ : ℂ → ℂ) : Prop :=
  let res := limUnder (𝓝[≠] (1 : ℂ)) (fun z => (z-1)*L z) / Complex.exp c
  ∀ (B : ∀ w, SpectralTest (N w).D (N w).h)
    (φ : FV) (Z : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : FR),
    let T := fun w (_ : w ∈ U) => { N w with B := B w }
    Continuous φ → (∃ f : block k i, ⇑f.val =ᵐ[traceVolume (finitePGLHaar F) η] φ) →
    TTSelectedWhittaker U T (fun w _ => x w i) (α k i) ξ s φ (h k) F₀ →
    (∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₀) = 1 →
    adjointEndpointFactors U T (fun w _ => x w i) ξ s φ (wt k) (α k i) Z R →
    ∀ g : ∀ w : P, w ∉ E → AdjointGoodData w, (∀ w hw, (g w hw).α = α k i w) →
      adjointImageIntegral E ξ s N h η₁ m μ g k B D res U φ Z R

omit [∀ j, (m j).IsHaarMeasure] [∀ w, (μ w).IsHaarMeasure] in
include v cover axis ha sep in
theorem harmonic_indexed_pair
    (bound : adjointCarrierBound E l r adm (fun w i => (D w).label (x w i)) tw s₀)
    (L₁ : ℝ → ℕ → ι → ℂ → ℂ)
    (raw : ∀ B, ∀ᶠ k in atTop, harmonicBaseRaw E η ξ N x h α W block D hh adm L₀ B k)
    (enlarged : ∀ᶠ R in atTop, ∀ B, ∀ᶠ k in atTop,
      harmonicBaseRaw (adjointCutoff E R) η ξ N x h α W block D hh adm (L₁ R) B k)
    (A : ℕ → ι → P → ℂ → ℂ) (L : ℕ → ι → ℂ → ℂ) (c : ℕ → ι → ℂ)
    (completed : ∀ᶠ k in atTop, ∀ i ∈ carrier k, harmonicIndexedEuler E h α k i (A k i) (L k i) (c k i))
    (first : ∀ᶠ k in atTop, ∀ i ∈ carrier k,
      harmonicImageMV E η ξ s N h α x η₁ block m μ k i (A k i) (L k i) (c k i) E (L₀ k i))
    (last : ∀ᶠ cut in atTop, ∀ᶠ k in atTop, ∀ i ∈ carrier k,
      harmonicImageMV E η ξ s N h α x η₁ block m μ k i (A k i) (L k i) (c k i)
        (adjointCutoff E cut) (L₁ cut k i)) :
    let onePair :=
      ∀ᶠ cut in atTop, ∀ᶠ j in atTop, ∀ i ∈ (s₀ j).image tw,
      ∃ (a : ℕ → ι → Finset (FinitePlace F) → ℂ) (B : ∀ w, SpectralTest (N w).D (N w).h)
        (φ ψ : TraceQuotient F → ℂ)
        (Z₁ Z₂ : ∀ w : FinitePlace F, LocalPGL (fieldAt w) → ℂ)
        (R₁ R₂ : InfinitePlace F → RealPGL → ℂ),
        harmonicRayPacket η ξ s N h α x W block a B E j (L₀ j) i φ Z₁ R₁ ∧
        harmonicRayPacket η ξ s N h α x W block a B (adjointCutoff E cut) j (L₁ cut j) i ψ Z₂ R₂ ∧
        adjointImageModel E ξ s N h α η₁ m μ j i B cut φ ψ Z₁ Z₂ R₁ R₂
    onePair ∧
    ∀ᶠ cut in atTop, ∀ᶠ j in atTop, ∀ i ∈ (s₀ j).image tw,
      ∀ (a : ℕ → ι → Finset (FinitePlace F) → ℂ) (B : ∀ w, SpectralTest (N w).D (N w).h)
        (φ ψ : TraceQuotient F → ℂ)
        (Z₁ Z₂ : ∀ w : FinitePlace F, LocalPGL (fieldAt w) → ℂ)
        (R₁ R₂ : InfinitePlace F → RealPGL → ℂ),
        harmonicRayPacket η ξ s N h α x W block a B E j (L₀ j) i φ Z₁ R₁ →
        harmonicRayPacket η ξ s N h α x W block a B (adjointCutoff E cut) j (L₁ cut j) i ψ Z₂ R₂ →
        adjointImageModel E ξ s N h α η₁ m μ j i B cut φ ψ Z₁ Z₂ R₁ R₂ := by
  intro onePair
  -- No lift family is needed for the packet projection of indexed rays.
  obtain ⟨_,_,a₀,B,φ,Z,R,small,big,_⟩ :=
    harmonic_indexed_rays E η v cover ξ s axis ha N D h hh α adm l r x tw s₀ L₀
      η₁ (idealClassResidue F) W block m μ bound L₁ sep raw enlarged
      (Λ:=Empty) (fun _ => 0) Empty.elim Empty.elim Empty.elim Empty.elim
      (fun u => Empty.elim u) 0 0
  have paired : onePair := by
    choose ν hν mass using fun w : P => mixed_local_haar_exists w
    letI : ∀ w, (ν w).IsHaarMeasure := hν
    filter_upwards [big,last] with cut hc hm₁
    filter_upwards [small,hc,completed,first,hm₁] with j hb he hj hm₀ hm'
    intro t ht
    let U := adjointCutoff E cut
    have p := hb t ht
    have q := he t ht
    refine ⟨a₀,B,φ E j (L₀ j) t,φ U j (L₁ cut j) t,Z E j (L₀ j) t,Z U j (L₁ cut j) t,
      R E j (L₀ j) t,R U j (L₁ cut j) t,p,q,?_⟩
    obtain ⟨_,⟨cont,sel,unit,_,fac⟩,mem⟩ := p
    obtain ⟨_,⟨cont',sel',unit',_,fac'⟩,mem'⟩ := q
    let T := fun w (_ : w ∈ E) => { N w with B := B w }
    obtain ⟨G,agree⟩ := adjoint_selected_base E T (fun w _ => x w t) ξ s
      (φ E j (L₀ j) t) (h j) (α j t) (L₀ j t) sel ν mass
    obtain ⟨mer,bad,pole,factor⟩ := hj t ht
    refine ⟨G,A j t,L j t,c j t,mer,agree,bad,pole,?_,
      hm₀ t ht B _ _ _ cont mem sel unit fac G agree,
      hm' t ht B _ _ _ cont' mem' sel' unit' fac' G agree⟩
    filter_upwards [factor] with z hz
    refine hz.trans ?_
    congr 2
    apply congrArg (fun f : P → ℂ => ∏' w, f w)
    funext w
    by_cases hw : w ∈ E
    · simp only [if_pos hw]
    simp only [if_neg hw,adjointNormParam,dif_pos hw,agree]
  exact ⟨paired,adjoint_paired_model E η ξ s N x h α W block η₁ m μ sep L₀ L₁ s₀ tw paired⟩

end QuadraticTwists.Hilbert.Hecke
