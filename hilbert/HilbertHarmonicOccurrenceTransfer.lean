import HilbertHarmonicCarrierPatch
import HilbertHarmonicPairedResidue

/-! §29, lines 6722–6739. Transfer the completed norm from one occurrence to
the selected unit vector. A separate source witness is allowed at each endpoint,
while the Rankin residue and the good models are shared. -/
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
local notation "occ" => harmonicCoefficientAt η ξ s N x H α W block k i
local notation "row" => harmonicRayPacket η ξ s N H α x W block

include hm hμ sep in
/-- Only one compatible completed law at an occurring squared coefficient is required.
The source and target may use different phases, spectral tests and representatives. -/
theorem harmonic_occurrence_transfer
    (a : ℕ → ι → Finset (FinitePlace F) → ℂ) (B : ∀ w, SpectralTest (N w).D (N w).h)
    (κ : ℝ) (U : Finset P) (sub : E ⊆ U)
    (g : ∀ w : P, w ∉ E → AdjointGoodData w)
    (same : ∀ w hw, (g w hw).α = α k i w) (J : ℂ)
    (source : ∃ (a' : ℕ → ι → Finset P → ℂ) (L' : ι → ℂ → ℂ),
      occ U (a' k i U) ∧
      harmonicCarrierCompleted E η ξ s N x H α block a' η₁ κ m μ U k i L' J)
    (L : ι → ℂ → ℂ) (φ : TraceQuotient F → ℂ)
    (Z : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : V → RealPGL → ℂ)
    (target : row a B U k L i φ Z R)
    (b : P → ℂ) (hb : ∀ w ∈ E, b w ≠ 0) :
    adjointEndpointCompleted E U (fun w _ => { N w with B := B w })
      g ξ s φ n₀ η₁ κ m μ v J b Z R := by
  obtain ⟨a',L',other,prev⟩ := source
  obtain ⟨chosen,⟨_,_,unit,coef,fac⟩,_⟩ := target
  have eq := harmonic_coefficient_unique η ξ s N x H α W block sep chosen other
  obtain ⟨real,norm,_⟩ := (harmonic_carrier_law E η v ξ s N x H α block a'
    η₁ κ m μ hm hμ U sub k i L' g same J).mp prev
  let T := fun w (_ : w ∈ U) => { N w with B := B w }
  refine (adjoint_endpoint_real_iff E U T (fun w _ => x w i) g ξ s φ n₀
    η₀ η₁ κ m μ sub (α k i) (fun w _ => same w _) unit hm hμ (a k i U)
    coef v J b Z R fac).mpr ⟨hb,real,?_⟩
  change adjointEndpointNorm E g (adjointMVConstant η₀ η₁ (adjointCompleteTwo F) κ)
    (fun _ => Real.pi) n₀ J U sub mixedTraceChar dF T (fun w _ => x w i) (a k i U)
  rw [adjoint_endpoint_finite] at norm ⊢
  rw [eq]
  exact norm

include v hm hμ sep in
/-- Recover the exceptional determinants and the completed residue for the selected
vector at one endpoint. Only the exceptional set E enters the deleted value. -/
theorem harmonic_occurrence_image
    (a : ℕ → ι → Finset (FinitePlace F) → ℂ) (B : ∀ w, SpectralTest (N w).D (N w).h)
    (U : Finset P) (sub : E ⊆ U)
    (g : ∀ w : P, w ∉ E → AdjointGoodData w)
    (same : ∀ w hw, (g w hw).α = α k i w)
    (D : P → ℂ → ℂ) (L : ℂ → ℂ) (c A : ℂ)
    (eu : harmonicIndexedEuler E H α k i (harmonicScalarExtension D) L c)
    (res : limUnder (𝓝[≠] (1:ℂ)) (fun z => (z-1)*L z) / Complex.exp c = (K₀ : ℂ) * A)
    (source : ∃ (a' : ℕ → ι → Finset P → ℂ) (L' : ι → ℂ → ℂ),
      occ U (a' k i U) ∧ harmonicCarrierCompleted E η ξ s N x H α block a' η₁ K₀ m μ U k i L'
        (A / adjointGammaFactor (fun j => n₀ j + 1) 1 * ∏ w ∈ E, harmonicDenAtOne D w))
    (L₀ : ι → ℂ → ℂ) (φ : TraceQuotient F → ℂ)
    (Z : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : V → RealPGL → ℂ)
    (target : row a B U k L₀ i φ Z R) :
    adjointImageIntegral E ξ s N H η₁ m μ g k B (harmonicScalarExtension D)
      (limUnder (𝓝[≠] (1:ℂ)) (fun z => (z-1)*L z) / Complex.exp c) U φ Z R := by
  have unit : ∀ w ∉ E, ‖(α k i w : ℂ)‖ = 1 := by
    intro w hw
    rw [← same w hw]
    exact (g w hw).ha
  obtain ⟨_,_,nz,eq⟩ := harmonic_real_deleted E H α k i D L c A unit eu res
  have r := harmonic_occurrence_transfer E η v ξ s N x H α W block η₁ m μ hm hμ sep
    k i a B K₀ U sub g same _ source L₀ φ Z R target (fun w => (harmonicDenAtOne D w)⁻¹) nz
  have loc : adjointSelectedValue E g (fun w => (harmonicDenAtOne D w)⁻¹) =
      fun w => if w ∈ E then (1-(Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹) /
        harmonicScalarExtension D w (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹
      else adjointEulerFactor w (adjointNormParam E g w) 1 := by
    funext w
    by_cases hw : w ∈ E
    · have ne : (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) ≠ 1 := by
        exact_mod_cast (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).ne'
      have nn : 1-(Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹ ≠ 0 :=
        sub_ne_zero.mpr (fun e => ne (inv_eq_one.mp e.symm))
      rw [adjointSelectedValue,if_pos hw,if_pos hw,harmonicDenAtOne,harmonicScalarExtension,
        div_eq_mul_inv,mul_inv,← mul_assoc,mul_inv_cancel₀ nn,one_mul]
    rw [adjointSelectedValue,if_neg hw,if_neg hw,adjoint_norm_local_value E g _ w hw,
      adjointNormParam,dif_pos hw]
    simp only [adjointEulerFactor,goodEuler,adjointPrimePower,adjointQ,Complex.ofReal_natCast,
      Complex.cpow_neg_one,mul_inv,inv_pow]
    ac_rfl
  have nr : (K₀ : ℂ) ≠ 0 := by exact_mod_cast (ideal_class_count_normalized F).2.2.1.ne'
  unfold adjointEndpointCompleted at r
  rw [eq,loc] at r
  rw [res]
  refine ⟨v,?_⟩
  simpa only [mul_div_cancel_left₀ _ nr] using r

include v hm hμ sep in
/-- A common Euler object and two independently witnessed shell norms yield the
paired image integrals for the actual base and enlarged packets. -/
theorem harmonic_occurrence_pair
    (a : ℕ → ι → Finset (FinitePlace F) → ℂ) (B : ∀ w, SpectralTest (N w).D (N w).h)
    (cut : ℝ) (D : P → ℂ → ℂ) (L : ℂ → ℂ) (c A : ℂ)
    (eu : harmonicIndexedEuler E H α k i (harmonicScalarExtension D) L c)
    (res : limUnder (𝓝[≠] (1:ℂ)) (fun z => (z-1)*L z) / Complex.exp c = (K₀ : ℂ) * A)
    (source : ∀ U, U = E ∨ U = adjointCutoff E cut →
      ∃ (a' : ℕ → ι → Finset P → ℂ) (L' : ι → ℂ → ℂ),
      occ U (a' k i U) ∧ harmonicCarrierCompleted E η ξ s N x H α block a' η₁ K₀ m μ U k i L'
        (A / adjointGammaFactor (fun j => n₀ j + 1) 1 * ∏ w ∈ E, harmonicDenAtOne D w))
    (L₀ L₁ : ι → ℂ → ℂ) (φ ψ : TraceQuotient F → ℂ)
    (Z Y : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R S : V → RealPGL → ℂ)
    (base : row a B E k L₀ i φ Z R)
    (large : row a B (adjointCutoff E cut) k L₁ i ψ Y S) :
    adjointImageModel E ξ s N H α η₁ m μ k i B cut φ ψ Z Y R S := by
  choose ν hν mass using fun w : P => mixed_local_haar_exists w
  letI : ∀ w, (ν w).IsHaarMeasure := hν
  let T := fun w (_ : w ∈ E) => { N w with B := B w }
  obtain ⟨G,agree⟩ := adjoint_selected_base E T (fun w _ => x w i) ξ s
    φ (H k) (α k i) (L₀ i) base.2.1.2.1 ν mass
  have applyAt := harmonic_occurrence_image E η v ξ s N x H α W block η₁ m μ hm hμ sep k i a B
  have small := applyAt E (Finset.Subset.refl _) G agree D L c A eu res (source E (Or.inl rfl))
    L₀ φ Z R base
  have big := applyAt (adjointCutoff E cut) subset_union_left G agree D L c A eu res
    (source _ (Or.inr rfl)) L₁ ψ Y S large
  obtain ⟨mer,bad,pole,factor⟩ := eu
  refine ⟨G,harmonicScalarExtension D,L,c,mer,agree,bad,pole,?_,small,big⟩
  filter_upwards [factor] with z hz
  refine hz.trans ?_
  congr 2
  apply congrArg (fun f : P → ℂ => ∏' w, f w)
  funext w
  by_cases hw : w ∈ E
  · simp only [if_pos hw]
  simp only [if_neg hw,adjointNormParam,dif_pos hw,agree]

end QuadraticTwists.Hilbert.Hecke
