import HilbertAdjointIntrinsicImage
import HilbertAdjointSignedEndpoints

/-! §29, lines 6753–6767 and 6978–6980. Assemble signed endpoint rows using
the ambient WW estimate and packet coefficients at both ends. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Asymptotics NumberField MeasureTheory Filter Topology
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

local notation "row" => harmonicRayPacket η ξ s N h α x W block
local notation "Input" => ι → ℂ → ℂ

/-- Lift and analytic inputs on the original family, before packet selection. -/
def adjointImageLift {Λ Χ : Type} (E : Finset P) (G : ℝ) (M : ℕ)
    (HD HX HU : ℝ) (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ)
    (K : ℝ) (Ω : Finset ι) (t : ι → ι) (b : ι → P → ℂˣ) : Prop :=
  ∃ (D U : Finset ι) (X : Finset Χ) (lift : ι → Λ) (tw : Χ → ι → ι)
    (a : ι → P → ℂˣ) (R : ι → P → ℂ → ℂ),
      (D.card:ℝ) ≤ HD * K^(1/16:ℝ) ∧ (X.card:ℝ) ≤ HX ∧
      ((Ω.filter (fun i => t i ∈ U)).card:ℝ) ≤ HU * K^(1/16:ℝ) ∧
      Function.Involutive t ∧
      (∀ i ∈ Ω \ D, lift i ∈ family (K^(2+1:ℝ))) ∧
      (∀ i ∈ Ω \ D, ∀ j ∈ Ω \ D, lift i = lift j → ∃ χ ∈ X, tw χ i = j) ∧
      (∀ i ∈ Ω \ D, t i ∉ U → ∀ w ∉ E, ‖(a i w:ℂ)‖ = 1 ∧
        (b (t i) w = a i w ∨ b (t i) w = -a i w ∨
          b (t i) w = (a i w)⁻¹ ∨ b (t i) w = -(a i w)⁻¹)) ∧
      (∀ i ∈ Ω \ D, let f := full (lift i)
        adjointDetModels E (fun w s => R i w (adjointPrimePower w s)) ∧
        adjointDetRay E (a i) (R i) f ∧
        (∃ c < Real.pi/3, ∃ B₁, f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓
          𝓟 (Complex.re ⁻¹' Set.Ioo (-1) 2)] fun z => Real.exp (B₁ * Real.exp (c * |z.im|))) ∧
        (∀ z : ℂ, z.re = 2 → ‖f z‖ ≤ K^G) ∧
        (∀ z : ℂ, z.re = -1 → ‖f z‖ ≤ K^G * (2+|z.im|)^M))
include v cover axis ha hm hμ sep in
theorem adjoint_intrinsic_rows {Λ Χ : Type}
    (bound : adjointCarrierBound E l r adm (fun w i => (D w).label (x w i)) tw s₀)
    (L₁ : ℝ → ℕ → ι → ℂ → ℂ)
    (raw : ∀ B, ∀ᶠ k in atTop, harmonicBaseRaw E η ξ N x h α W block D hh adm L₀ B k)
    (enlarged : ∀ᶠ R in atTop, ∀ B, ∀ᶠ k in atTop,
      harmonicBaseRaw (adjointCutoff E R) η ξ N x h α W block D hh adm (L₁ R) B k)
    (b : ℕ → ι → P → ℂˣ)
    (signed : ∀ᶠ j in atTop, ∀ t ∈ carrier j, ∀ w ∉ E,
      let u := α j t w
      ‖(u:ℂ)‖ = 1 ∧ (b j t w = u ∨ b j t w = -u ∨
        b j t w = u⁻¹ ∨ b j t w = -u⁻¹))
    (G : ℝ) (M : ℕ) (B₀ L HD HX HU : ℝ) (family : ℝ → Finset Λ)
    (full : Λ → ℂ → ℂ) (K : ℕ → ℝ)
    (size : ∀ᶠ j in atTop, (∏ u, (↑(2*h j u : ℕ) : ℝ)) = K j)
    (lifts : ∀ᶠ j in atTop, adjointImageLift (Χ:=Χ) E G M HD HX HU family full
      (K j) (s₀ j) tw (b j))
    (ambient : ∀ᶠ j in atTop, ∃ (p : Finset ι) (v : ι → ℝ) (ρ : ι → Finset P → ℂ),
      carrier j ⊆ p ∧ (∀ t ∈ carrier j, occ j t E (ρ t E)) ∧
      (∀ t ∈ p, (if t ∈ carrier j then adjointWeightedMass (wt j) ρ E t else 0) ≤ v t) ∧
      (∀ t ∈ p, ∀ w ∉ E, ‖(b j t w:ℂ)‖ = 1) ∧
      WW (mixedPrimeSet E) (K j) B₀ L p v (fun t => harmonicTraceCoeff E (b j t))) :
    ∃ (a : ℕ → ι → Finset P → ℂ) (B : ∀ w, SpectralTest (N w).D (N w).h)
      (φ : Finset P → ℕ → Input → ι → FV)
      (Z : Finset P → ℕ → Input → ι → ∀ w : P, LocalPGL (fieldAt w) → ℂ)
      (R : Finset P → ℕ → Input → ι → FR),
      let ready := fun U k L i => row a B U k L i (φ U k L i) (Z U k L i) (R U k L i)
      let cF := adjointFieldConstant C (fun _ : V => Real.pi)
      let d := fun k i T => adjointWeightedMass (wt k) (a k) T i
      let weights := fun k u => 2*h k u
      0 < cF ∧
      (∀ᶠ cut in atTop, ∀ᶠ j in atTop, ∀ t ∈ carrier j,
        ready E j (L₀ j) t ∧ ready (adjointCutoff E cut) j (L₁ cut j) t) ∧
      ((∀ᶠ cut in atTop, ∀ᶠ j in atTop, ∀ t ∈ carrier j,
        let U := adjointCutoff E cut
        let Y := L₁ cut j
        adjointImageModel E ξ s N h α η₁ m μ j t B cut
          (φ E j (L₀ j) t) (φ U j Y t) (Z E j (L₀ j) t) (Z U j Y t)
          (R E j (L₀ j) t) (R U j Y t)) →
       ∀ᶠ cut in atTop, ∀ᶠ j in atTop,
        adjointSignedEndpointRow (Χ:=Χ) E G M B₀ L cF HD HX HU family full
          (K j) (weights j) (carrier j) (d j) cut) := by
  have agree : ∀ᶠ j in atTop, ∀ t ∈ carrier j, ∀ w ∉ E,
      adjointTraceSq (b j t w) = adjointTraceSq (α j t w) := by
    filter_upwards [signed] with j hj
    intro t ht w hw
    obtain ⟨unit,hs⟩ := hj t ht w hw
    obtain ⟨inv,neg⟩ := adjoint_trace_inverse _ unit
    rcases hs with e|e|e|e
    · rw [e]
    · exact (congrArg adjointTraceSq e).trans neg
    · exact (congrArg adjointTraceSq e).trans inv
    · have hu : ‖(((α j t w)⁻¹:ℂˣ):ℂ)‖ = 1 := by
        rw [Units.val_inv_eq_inv_val,norm_inv,unit,inv_one]
      exact (congrArg adjointTraceSq e).trans
        ((adjoint_trace_inverse _ hu).2.trans inv)
  obtain ⟨a,B,φ,Z,R,pos,hk,ends⟩ := adjoint_intrinsic_image E η v cover ξ s axis ha
    N D h hh α adm l r x tw s₀ L₀ η₁ W block m μ hm hμ sep bound L₁ raw enlarged b agree
  refine ⟨a,B,φ,Z,R,?_⟩
  intro ready cF d weights
  refine ⟨pos,?_,?_⟩
  · filter_upwards [ends] with cut hc
    filter_upwards [hc] with j hj
    intro t ht
    exact ⟨(hj t ht).1,(hj t ht).2.1⟩
  intro comparisons
  filter_upwards [ends,comparisons] with cut hc hm'
  filter_upwards [hc,hm',size,lifts,ambient] with j hj comp eq lift ww
  obtain ⟨D',U,X,f,twist,src,T,cD,cX,cU,inv,mem,fiber,relation,models⟩ := lift
  obtain ⟨p,v',ρ,sub,occurs,major,unit,sieve⟩ := ww
  have values (t) (ht : t ∈ carrier j) := (hj t ht).2.2.2 (comp t ht)
  refine ⟨s₀ j,D',U,X,f,twist,tw,src,b j,T,p,v',rfl,cD,cX,cU,inv,mem,fiber,
    relation,models,sub,fun t ht => (values t ht).1,?_,unit,sieve,hk j,eq,?_⟩
  · intro t ht
    have hmajor := major t ht
    by_cases hi : t ∈ carrier j
    · have coeff := (hj t hi).2.2.1 E (Or.inl rfl) _ (occurs t hi)
      have he : adjointWeightedMass (wt j) ρ E t = d j t E := by
        unfold d adjointWeightedMass adjointMass
        exact congrArg (fun z : ℝ => z / ((Real.sqrt (absDiscWW F) * ∏ u, projMass (wt j u)) *
          ∏ w ∈ E, adjointZetaOne w)) coeff
      rw [if_pos hi,he] at hmajor
      rw [if_pos hi]
      exact hmajor
    · rw [if_neg hi] at hmajor
      rw [if_neg hi]
      exact hmajor
  intro t ht
  obtain ⟨_,_,w,norm,ray,corr⟩ := values t ht
  exact ⟨w,norm,fun _ => ray,corr⟩

end QuadraticTwists.Hilbert.Hecke
