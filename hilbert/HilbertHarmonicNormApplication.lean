import HilbertHarmonicOccurrenceTransfer
import HilbertHarmonicRightNorm
import HilbertAdjointIntrinsicWeight

/-! §29, lines 6722–6739. Use a single completed MV integral on a
compatible occurrence to compute the actual selected mass. The Rankin
germ is indexed by the original squared good traces. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 200000
variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar
variable (E : Finset (FinitePlace F))
    (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (v : InfinitePlace F)
    (ξ : Measure (AdeleRing (𝓞 F) F)) (s : Set (AdeleRing (𝓞 F) F))
    (N : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
      (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (x : ∀ w, ι → (N w).D.Ω)
    (H : ℕ → InfinitePlace F → ℕ) (α : ℕ → ι → FinitePlace F → ℂˣ)
    (W : ℕ → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (block : ℕ → ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (η₁ : Measure (TraceGroup F)) [η₁.IsHaarMeasure]
    (m : InfinitePlace F → Measure ℝˣ) [∀ j, (m j).IsHaarMeasure]
    (μ : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
    (hm : ∀ j, m j (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) =
      differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w)
    (sep : ∀ k i j, j ≠ i → ∀ y ∈ block k i, ∀ z ∈ block k j, ⟪y,z⟫_ℂ = 0)
    (k : ℕ) (i : ι)
local notation "η₀" => Measure.prod (finitePGLHaar F) (Measure.pi η)
local notation "dF" => localExponent (differentIdeal ℤ (𝓞 F))
local notation "n₀" => (fun j => 2 * H k j - 1)
local notation "K₀" => idealClassResidue F
local notation "row" => harmonicRayPacket η ξ s N H α x W block


local notation "C" => adjointMVConstant η₀ η₁ (adjointCompleteTwo F) K₀

include v hm hμ sep in
/-- The source and target are normalized packets at the translated index.
The MV hypothesis is imposed only on the designated source. Set tw to the
identity to apply the result to the original index. -/
theorem harmonic_norm_application
    (tw : ι → ι) (hh : ∀ j, 2 ≤ H k j)
    (unit : ∀ w ∉ E, ‖(α k i w : ℂ)‖ = 1)
    (tr : ∀ w ∉ E, adjointTraceSq (α k i w) = adjointTraceSq (α k (tw i) w))
    (G : ∀ w : P, w ∉ E → AdjointGoodData w)
    (agree : ∀ w hw, (G w hw).α = α k (tw i) w)
    (pol : P → ℂ → ℂ) (R g : ℂ → ℂ)
    (eu : harmonicIndexedEuler E H α k i (harmonicScalarExtension pol) R 0)
    (dg : DifferentiableAt ℂ g 1)
    (fact : ∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
      R z = adjointCompleteZeta F z * (adjointGammaFactor (fun j => 2*H k j) z * g z))
    (a' : ℕ → ι → Finset P → ℂ) (B' : ∀ w, SpectralTest (N w).D (N w).h)
    (L' : ι → ℂ → ℂ) (ψ : TraceQuotient F → ℂ)
    (Y : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (S : V → RealPGL → ℂ)
    (source : row a' B' E k L' (tw i) ψ Y S)
    (v₀ : V)
    (mv : adjointEndpointCompleted E E (fun w _ => { N w with B := B' w })
      G ξ s ψ n₀ η₁ K₀ m μ v₀ (g 1 * ∏ w ∈ E, harmonicDenAtOne pol w)
      (fun w => (harmonicDenAtOne pol w)⁻¹) Y S)
    (a : ℕ → ι → Finset P → ℂ) (B : ∀ w, SpectralTest (N w).D (N w).h)
    (L : ι → ℂ → ℂ) (φ : TraceQuotient F → ℂ)
    (Z : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (Y₀ : V → RealPGL → ℂ)
    (target : row a B E k L (tw i) φ Z Y₀) :
    let T := fun w (_ : w ∈ E) => { N w with B := B w }
    let ρ := ttLineCoefficient E T ξ s φ
    let J := g 1 * ∏ w ∈ E, harmonicDenAtOne pol w
    let d := adjointMass (fun _ => ‖ρ‖^2)
      (Real.sqrt (absDiscWW F) * ∏ u, projMass (2*H k u-1)) E
    let W' := J.re / adjointDeletedTwo E
    let cF := adjointFieldConstant C (fun _ : V => Real.pi)
    g 1 ≠ 0 ∧ ‖a k (tw i) E‖^2 = ‖ρ‖^2 ∧
    (J.re : ℂ) = J ∧ adjointRayValue E (fun w => adjointTraceSq (α k i w)) J ∧
    adjointRayValue E (fun w => adjointTraceSq (α k (tw i) w)) J ∧
    0 < cF ∧ 0 < d ∧ 0 < W' ∧ (W' : ℂ) * adjointZetaDen E 0 = J ∧
    d * W' = cF / ∏ u, (↑(2*H k u-1 : ℕ) : ℝ) := by
  intro T ρ J d W' cF
  obtain ⟨mr,models,pr,euler⟩ := eu
  have val := harmonic_right_quotient (H k) hh R g dg mr pr fact
  obtain ⟨mz,pz,zeta⟩ := harmonic_completed_germ F
  have eq := harmonic_pole_ratio (harmonicCompletedGerm F) R mr pr mz pz
  rw [val.1,show harmonicPoleValue (harmonicCompletedGerm F) = (K₀ : ℂ) from
    harmonic_zeta_normalization _ mz pz zeta] at eq
  have nr : (K₀ : ℂ) ≠ 0 := by exact_mod_cast (ideal_class_count_normalized F).2.2.1.ne'
  let A := g 1 * adjointGammaFactor (fun j => 2*H k j) 1
  have res : limUnder (𝓝[≠] (1:ℂ)) (fun z => (z-1)*R z) / Complex.exp 0 = (K₀ : ℂ) * A := by
    rw [Complex.exp_zero,div_one,mul_comm (K₀ : ℂ)]
    exact (div_eq_iff nr).mp eq
  have wt : (fun j => n₀ j + 1) = (fun j => 2*H k j) := by
    funext j
    have := hh j
    change 2 * H k j - 1 + 1 = _
    omega
  have cancel : A / adjointGammaFactor (fun j => n₀ j + 1) 1 = g 1 := by
    have ng := (adjoint_arch_pole n₀).2
    rw [wt] at ng ⊢
    exact mul_div_cancel_right₀ _ ng
  have line (w : P) (hw : w ∉ E) (z : ℂ) :
      adjointEulerFactor w (α k i w) z = adjointEulerFactor w (α k (tw i) w) z := by
    apply adjoint_ray_factor_eq w z _ _ (unit w hw) _ (tr w hw)
    rw [← agree w hw]
    exact (G w hw).ha
  have translated : harmonicIndexedEuler E H α k (tw i) (harmonicScalarExtension pol) R 0 := by
    refine ⟨mr,models,pr,?_⟩
    filter_upwards [euler] with z hz
    refine hz.trans ?_
    congr 2
    apply congrArg (fun f : P → ℂ => ∏' w, f w)
    funext w
    by_cases hw : w ∈ E
    · simp only [if_pos hw]
    simp only [if_neg hw,line w hw]
  have sel := harmonic_occurrence_image E η v ξ s N x H α W block η₁ m μ hm hμ sep
    k (tw i) a B E (Finset.Subset.refl _) G agree pol R 0 A translated res (by
      rw [cancel]
      refine ⟨a',L',source.1,B',ψ,Y,S,G,v₀,fun w => (harmonicDenAtOne pol w)⁻¹,
        source.2.1,source.2.2,?_,mv⟩
      intro w hw
      rw [agree]) L φ Z Y₀ target
  obtain ⟨v₁,integral⟩ := sel
  obtain ⟨_,_,_,factor⟩ := translated
  have main := adjoint_intrinsic_weight E η v ξ s N H α x η₁ W block m μ a hm hμ sep
    G k (tw i) agree hh (harmonicScalarExtension pol) models R 0 mr pr (by
      filter_upwards [factor] with z hz
      refine hz.trans ?_
      congr 2
      apply congrArg (fun f : P → ℂ => ∏' w, f w)
      funext w
      by_cases hw : w ∈ E
      · simp only [if_pos hw]
      simp only [if_neg hw,adjointNormParam,dif_pos hw,agree])
    ⟨B,L,φ,Z,Y₀,v₁,target,integral⟩
  have loc (w : P) :
      (1-(Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹)⁻¹ *
      harmonicScalarExtension pol w (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹ =
      harmonicDenAtOne pol w := by
    have ne : (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) ≠ 1 := by
      exact_mod_cast (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).ne'
    exact inv_mul_cancel_left₀ (sub_ne_zero.mpr (fun e => ne (inv_eq_one.mp e.symm))) _
  have reduce (z : ℂ) : (K₀ : ℂ) * A / z / (K₀ : ℂ) = A / z := by
    rw [div_right_comm,mul_div_cancel_left₀ _ nr]
  simp only [res,loc,reduce,cancel] at main
  obtain ⟨real,ray,hc,hd,hw,hz,identity⟩ := main
  have orig : adjointRayValue E (fun w => adjointTraceSq (α k i w)) J := by
    obtain ⟨b,β,f,matchB,rest⟩ := ray
    refine ⟨b,β,f,?_,rest⟩
    intro w hw
    exact ⟨(matchB w hw).1,(matchB w hw).2.trans (tr w hw).symm⟩
  have coef : ‖a k (tw i) E‖^2 = ‖ρ‖^2 := target.2.1.2.2.2.1
  have mass : adjointMass (fun U => ‖a k (tw i) U‖^2)
      (Real.sqrt (absDiscWW F) * ∏ u, projMass (2*H k u-1)) E = d := by
    simp only [d, adjointMass, coef]
  rw [mass] at hd identity
  exact ⟨val.2,coef,real,orig,ray,hc,hd,hw,hz,identity⟩

end QuadraticTwists.Hilbert.Hecke
