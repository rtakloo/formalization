import HilbertAdjointIntrinsicCutoff

/-! §29, lines 6753–6767. Choose indexed endpoint packets before imposing the two
integral comparisons. Transfer both mass identities to the signed image. -/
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


def adjointImageIntegral (B : ∀ w, SpectralTest (N w).D (N w).h)
    (D : P → ℂ → ℂ) (r : ℂ) (U : Finset P)
    (φ : FV) (Z : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : FR) : Prop :=
  ∃ v₀ : V,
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
 

local notation "row" => harmonicRayPacket η ξ s N h α x W block
local notation "Input" => ι → ℂ → ℂ

def adjointImageModel (B : ∀ w, SpectralTest (N w).D (N w).h) (cut : ℝ)
    (φ ψ : FV) (Z Y : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R S : FR) : Prop :=
  ∃ (g : ∀ w : P, w ∉ E → AdjointGoodData w) (D : P → ℂ → ℂ)
    (L : ℂ → ℂ) (c : ℂ) (hmer : MeromorphicAt L 1),
    (∀ w hw, (g w hw).α = α k i w) ∧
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
          else (1-adjointPrimePower w z)⁻¹ * adjointEulerFactor w (adjointNormParam E g w) z) *
          (Complex.Gammaℝ z ^ Fintype.card V *
            adjointGammaFactor (fun v => 2*h k v-1+1) z))) ∧
    let res := limUnder (𝓝[≠] (1 : ℂ)) (fun z => (z-1)*L z) / Complex.exp c
    adjointImageIntegral E ξ s N h η₁ m μ g k B D res E φ Z R ∧
    adjointImageIntegral E ξ s N h η₁ m μ g k B D res (adjointCutoff E cut) ψ Y S

include v cover axis ha hm hμ sep in
theorem adjoint_intrinsic_image
    (bound : adjointCarrierBound E l r adm (fun w i => (D w).label (x w i)) tw s₀)
    (L₁ : ℝ → ℕ → ι → ℂ → ℂ)
    (raw : ∀ B, ∀ᶠ k in atTop, harmonicBaseRaw E η ξ N x h α W block D hh adm L₀ B k)
    (enlarged : ∀ᶠ R in atTop, ∀ B, ∀ᶠ k in atTop,
      harmonicBaseRaw (adjointCutoff E R) η ξ N x h α W block D hh adm (L₁ R) B k)
    (b : ℕ → ι → P → ℂˣ)
    (agree : ∀ᶠ k in atTop, ∀ i ∈ carrier k, ∀ w ∉ E,
      adjointTraceSq (b k i w) = adjointTraceSq (α k i w)) :
    ∃ (a : ℕ → ι → Finset P → ℂ) (B : ∀ w, SpectralTest (N w).D (N w).h)
      (φ : Finset P → ℕ → Input → ι → FV)
      (Z : Finset P → ℕ → Input → ι → ∀ w : P, LocalPGL (fieldAt w) → ℂ)
      (R : Finset P → ℕ → Input → ι → FR),
      let ready := fun U k L i => row a B U k L i (φ U k L i) (Z U k L i) (R U k L i)
      let cF := adjointFieldConstant C (fun _ : V => Real.pi)
      let d := fun k i T => adjointWeightedMass (wt k) (a k) T i
      let weights := fun k u => 2*h k u
      0 < cF ∧ (∀ k u, 4 ≤ weights k u) ∧
      ∀ᶠ cut in atTop, ∀ᶠ k in atTop, ∀ i ∈ carrier k,
        let U := adjointCutoff E cut
        let L := L₁ cut k
        ready E k (L₀ k) i ∧ ready U k L i ∧
        (∀ T, T = E ∨ T = U → ∀ z, occ k i T z → ‖z‖^2 = ‖a k i T‖^2) ∧
        (adjointImageModel E ξ s N h α η₁ m μ k i B cut
          (φ E k (L₀ k) i) (φ U k L i) (Z E k (L₀ k) i) (Z U k L i)
          (R E k (L₀ k) i) (R U k L i) →
        0 < d k i E ∧ 0 < d k i U ∧ ∃ w : ℝ,
          d k i E * w = cF / (∏ u, ((weights k u:ℝ)-1)) ∧
          adjointRayValue E (fun u => adjointTraceSq (b k i u))
            ((w:ℂ) * adjointZetaDen E 0) ∧
          d k i U = d k i E * adjointCorrection E cut (fun u => 2*(b k i u:ℂ).re)) := by
  obtain ⟨a,sel,zero,_,large,base,_⟩ := harmonic_joint_shells E η v cover ξ s axis ha
    N x h α W block D hh adm L₀ sep L₁ raw enlarged
  obtain ⟨_,_,small,big,_⟩ := adjoint_carrier_active E η v cover ξ s axis ha N D x h hh α
    W block adm a l r tw s₀ bound sel zero L₀ L₁ large base
  obtain ⟨B,_,first,last⟩ := harmonic_indexed_endpoints E η v cover ξ s axis ha N x h α
    W block D hh adm L₀ sep a sel l r tw s₀ bound L₁ raw enlarged
  choose! φ Z R useRow using fun U k L i
      (ex : ∃ f z r, row a B U k L i f z r) => ex
  refine ⟨a,B,φ,Z,R,?_⟩
  intro ready cF d weights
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
  have pos : 0 < C := adjoint_mv_constant_pos η₀ η₁ (adjoint_complete_two F).1
    (ideal_class_count_normalized F).2.2.1
  refine ⟨adjoint_field_constant_pos _ _ pos (fun _ => Real.pi_pos),?_,?_⟩
  · intro j u
    have := hh j u
    unfold weights
    omega
  filter_upwards [bg] with cut hcut
  filter_upwards [sm,hcut,agree] with j base added sameSq
  intro t ht U L
  have one := base t ht
  have two := added t ht
  refine ⟨one,two,?_,?_⟩
  · intro T hT z hz
    apply harmonic_coefficient_unique η ξ s N x h α W block sep hz
    rcases hT with rfl|rfl
    · exact one.1
    · exact two.1
  rintro ⟨G,A,H,c,mer,matchG,models,ord,matchH,⟨v₁,mv₁⟩,⟨v₂,mv₂⟩⟩
  obtain ⟨_,hp,_,hu,_,norm,transfer⟩ := adjoint_intrinsic_cutoff E η v ξ s N h α x η₁
    W block m μ a hm hμ sep G j t matchG cut (hh j) A models H c mer ord matchH
    ⟨B,L₀ j,_,_,_,v₁,one,mv₁⟩ ⟨B,L,_,_,_,v₂,two,mv₂⟩
  obtain ⟨ray,_,corr⟩ := transfer (fun u => 2*(b j t u:ℂ).re) (sameSq t ht)
  exact ⟨hp,hu,_,norm,ray,corr⟩

end QuadraticTwists.Hilbert.Hecke
