import HilbertAdjointIntrinsicRows
import HilbertHarmonicCapMass

/-! §29, lines 6753–6767. A fixed local test across the growing
ambient family yields a WW majorant for the exact signed image. -/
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

include v cover axis ha hm hμ sep in
theorem adjoint_intrinsic_ambient {Λ Χ : Type}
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

  obtain ⟨ρ,sel,zero,_,_,base,_⟩ := harmonic_joint_shells E η v cover ξ s axis ha
    N x h α W block D hh adm L₀ sep L₁ raw enlarged
  let b := fun j t U => ‖ρ j t U‖^2
  obtain ⟨cap,p,grow,pos,spec,ray,pkt⟩ := harmonic_cap_families E η v cover ξ s axis ha
    N D (fun w _ => x w) h hh α L₀ b
    (fun j t => adm j t ∧ ∀ w ∉ E, ((D w).label (x w t)).1 = 0) base
  choose B test using fun w : P => harmonic_packet_cutoff w (N w) (D w)
    (mixed_trace_exact w) (r w) (l w)
  let T := fun w (_ : w ∈ E) => { N w with B := B w }
  let B₀ := ∏ w ∈ E, familyIntegral E mixedTraceChar T w
  let L := ttWWCost E T (1/4)
  have high : ∀ᶠ j in atTop, ∀ w : E, max 2 (l w.val + 2*r w.val) ≤ cap j :=
    eventually_all.mpr fun w => grow.eventually (eventually_ge_atTop _)
  have sub : ∀ᶠ j in atTop, carrier j ⊆ p j := by
    filter_upwards [spec,high] with j hj above
    intro t ht
    obtain ⟨out,inside⟩ := bound j t ht
    exact (hj t).mpr ⟨out,fun w => (inside w.val w.property).trans (above w)⟩
  have signed : ∀ᶠ j in atTop, ∀ t ∈ carrier j, ∀ w ∉ E,
      let u := α j t w
      ‖(u:ℂ)‖ = 1 ∧ (α j t w = u ∨ α j t w = -u ∨ α j t w = u⁻¹ ∨ α j t w = -u⁻¹) := by
    filter_upwards [sub,ray] with j inc hj
    exact fun t ht w hw => ⟨(hj t (inc ht)).2.2 w hw, Or.inl rfl⟩
  refine ⟨B₀,L,adjoint_intrinsic_rows E η v cover ξ s axis ha N D h hh α adm l r x
    tw s₀ L₀ η₁ W block m μ hm hμ sep bound L₁ raw enlarged α signed
    G M B₀ L HD HX HU family full K size lifts ?_⟩
  filter_upwards [sub,ray,pkt (fun w _ => B w),size] with j inc hj pk volume
  let factor := fun t => ∏ w ∈ E, (B w).A (x w t)
  let d := fun t => adjointMass (b j t) (harmonicScale (h j)) E
  have active (t) (ht : t ∈ carrier j) : factor t = 1 := by
    apply prod_eq_one
    intro w hw
    rw [test,if_pos ((bound j t ht).2 w hw)]
  have nonneg (t) : 0 ≤ factor t := by
    apply prod_nonneg
    intro w _
    rw [test]
    split <;> norm_num
  refine ⟨p j,fun t => d t * factor t,ρ j,inc,?_,?_,fun t ht => (hj t ht).2.2,?_⟩
  · intro t ht
    apply sel
    by_contra hn
    have hp := pos j t (inc ht)
    simp [b,zero j t E hn] at hp
  · intro t ht
    by_cases hi : t ∈ carrier j
    · rw [if_pos hi]
      change d t ≤ d t * factor t
      rw [active t hi,mul_one]
    rw [if_neg hi]
    apply mul_nonneg _ (nonneg t)
    apply div_nonneg (pos j t ht).le
    unfold harmonicScale
    rw [mul_right_comm]
    exact (spectralDen_pos E (fun u => 2*h j u-1) (fun u => (tt_row_weight (hh j u)).1)).le
  have ww := harmonic_packet_ww E T η v cover ξ s axis ha (h j) (hh j)
    (fun w _ => x w) (α j) (L₀ j) (b j) (p j) pk
  have coeff : (fun t => ∏ w ∈ E, if hw : w ∈ E then (T w hw).B.A (x w t) else 1) =
      factor := by
    funext t
    apply prod_congr rfl
    intro w hw
    rw [dif_pos hw]
  have scale : (∏ u, 2 * (h j u:ℝ)) = K j := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using volume
  rw [coeff,scale] at ww
  exact ww

end QuadraticTwists.Hilbert.Hecke
