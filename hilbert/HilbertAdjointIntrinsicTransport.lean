import HilbertAdjointIntrinsicAmbient

/-! §29, lines 6753–6767. The signed row only uses the two masses
on the selected family. The original vectors still carry the two
integral comparisons when the scalar representatives change. -/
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

theorem adjoint_signed_endpoint_transport {F ι Λ Χ : Type} [Field F] [NumberField F]
    {E : Finset (FinitePlace F)} {G : ℝ} {M : ℕ} {B L c HD HX HU : ℝ}
    {family : ℝ → Finset Λ} {full : Λ → ℂ → ℂ}
    {K : ℝ} {k : InfinitePlace F → ℕ} {s : Finset ι}
    {m n : ι → Finset (FinitePlace F) → ℝ} {cut : ℝ}
    (source : adjointSignedEndpointRow (Χ:=Χ) E G M B L c HD HX HU family full K k s m cut)
    (same : ∀ i ∈ s, m i E = n i E ∧ m i (adjointCutoff E cut) = n i (adjointCutoff E cut)) :
    adjointSignedEndpointRow (Χ:=Χ) E G M B L c HD HX HU family full K k s n cut := by
  obtain ⟨Ω,D,U,X,lift,tw,t,a,b,T,p,v,eqS,cD,cX,cU,ht,hu,fib,signed,models,
    sub,pos,dom,unit,ww,hk,weight,ends⟩ := source
  subst s
  refine ⟨Ω,D,U,X,lift,tw,t,a,b,T,p,v,rfl,cD,cX,cU,ht,hu,fib,signed,models,
    sub,?_,?_,unit,ww,hk,weight,?_⟩
  · intro i hi
    exact (pos i hi).trans_eq (same i hi).1
  · intro i hi
    have bound := dom i hi
    change (if i ∈ Ω.image t then m i E else 0) ≤ v i at bound
    change (if i ∈ Ω.image t then n i E else 0) ≤ v i
    by_cases inc : i ∈ Ω.image t
    · rw [← (same i inc).1]
      exact bound
    · simpa only [if_neg inc] using bound
  intro i hi
  obtain ⟨w,norm,ray,large⟩ := ends i hi
  obtain ⟨base,cutoff⟩ := same i hi
  refine ⟨w,?_,ray,?_⟩
  · exact (congrArg (· * w) base.symm).trans norm
  · exact cutoff.symm.trans (large.trans (congrArg
      (· * adjointCorrection E cut (fun u => 2 * (b i u:ℂ).re)) base))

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

include v cover axis ha hm hμ sep in
theorem adjoint_intrinsic_transport {Λ Χ : Type}
    (bound : adjointCarrierBound E l r adm (fun w i => (D w).label (x w i)) tw s₀)
    (L₁ : ℝ → ℕ → ι → ℂ → ℂ)
    (raw : ∀ B, ∀ᶠ k in atTop, harmonicBaseRaw E η ξ N x h α W block D hh adm L₀ B k)
    (enlarged : ∀ᶠ R in atTop, ∀ B, ∀ᶠ k in atTop,
      harmonicBaseRaw (adjointCutoff E R) η ξ N x h α W block D hh adm (L₁ R) B k)
    (G : ℝ) (M : ℕ) (HD HX HU : ℝ) (family : ℝ → Finset Λ)
    (full : Λ → ℂ → ℂ) (K : ℕ → ℝ)
    (size : ∀ᶠ j in atTop, (∏ u, (↑(2*h j u : ℕ) : ℝ)) = K j)
    (lifts : ∀ᶠ j in atTop, adjointImageLift (Χ:=Χ) E G M HD HX HU family full
      (K j) (s₀ j) tw (α j)) :
    ∃ (B₀ L : ℝ) (a : ℕ → ι → Finset P → ℂ) (B : ∀ w, SpectralTest (N w).D (N w).h)
      (φ : Finset P → ℕ → Input → ι → FV)
      (Z : Finset P → ℕ → Input → ι → ∀ w : P, LocalPGL (fieldAt w) → ℂ)
      (R : Finset P → ℕ → Input → ι → FR),
      let ready := fun U k L i => row a B U k L i (φ U k L i) (Z U k L i) (R U k L i)
      let cF := adjointFieldConstant C (fun _ : V => Real.pi)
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
       ∀ᶠ cut in atTop, ∀ᶠ j in atTop, ∀ ρ : ι → Finset P → ℂ,
        (∀ i ∈ carrier j, ∀ T, T = E ∨ T = adjointCutoff E cut →
          (∃ z, occ j i T z) → occ j i T (ρ i T)) →
        adjointSignedEndpointRow (Χ:=Χ) E G M B₀ L cF HD HX HU family full
          (K j) (weights j) (carrier j) (fun i T => adjointWeightedMass (wt j) ρ T i) cut) := by
  obtain ⟨B₀,L,a,B,φ,Z,R,pos,packets,rows⟩ := adjoint_intrinsic_ambient E η v cover
    ξ s axis ha N D h hh α adm l r x tw s₀ L₀ η₁ W block m μ hm hμ sep
    bound L₁ raw enlarged G M HD HX HU family full K size lifts
  refine ⟨B₀,L,a,B,φ,Z,R,?_⟩
  intro ready cF weights
  refine ⟨pos,packets,?_⟩
  intro comparisons
  filter_upwards [packets,rows comparisons] with cut hp hr
  filter_upwards [hp,hr] with j hj source
  intro ρ select
  apply adjoint_signed_endpoint_transport source
  intro i hi
  have transfer (T : Finset P) (ht : T = E ∨ T = adjointCutoff E cut)
      (first : occ j i T (a j i T)) :
      adjointWeightedMass (wt j) (a j) T i = adjointWeightedMass (wt j) ρ T i := by
    have equal := harmonic_coefficient_unique η ξ s N x h α W block sep first
      (select i hi T ht ⟨_,first⟩)
    exact congrArg (fun z : ℝ => z / ((Real.sqrt (absDiscWW F) * ∏ u, projMass (wt j u)) *
      ∏ w ∈ T, adjointZetaOne w)) equal
  exact ⟨transfer _ (Or.inl rfl) (hj i hi).1.1,transfer _ (Or.inr rfl) (hj i hi).2.1⟩

end QuadraticTwists.Hilbert.Hecke
