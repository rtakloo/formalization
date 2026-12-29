import HilbertAdjointIntrinsicWeight

/-! §29, lines 6753–6767. Normalize the prescribed squared packet
coefficient against the deleted value of the same determinant model. -/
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

omit [ξ.IsAddHaarMeasure] [ξ.Regular] in
include v hm hμ sep same in
theorem adjoint_intrinsic_enlarge (U : Finset P) (hu : E ⊆ U) (weight : ∀ u, 2 ≤ h k u)
    (D : P → ℂ → ℂ)
    (models : ∀ w ∈ E, ∃ (I : Type) (ρ : I → M) (N : M) (g : Mˣ)
      (hi : ∀ i, ∃ j, (↑g⁻¹ : M) * ρ i * (g : M) = ρ j)
      (back : (↑g⁻¹ : M) * N * (g : M) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) • N),
      IsNilpotent N ∧
      (N = 0 → ∃ (S : Mˣ) (d : Fin 2 → ℂ),
        (S : M) * (g : M) * (↑S⁻¹ : M) = Matrix.diagonal d ∧ ∀ i, ‖d i‖ = 1) ∧
      ∀ x : ℂ, D w x = LinearMap.det (LinearMap.id - x •
        adjointFrobeniusOn g _ (adjoint_frobenius_kernel ρ N g hi ⟨_,back⟩)))
    (L : ℂ → ℂ) (c : ℂ) (hmer : MeromorphicAt L 1)
    (ho : hmer.order = ((-1 : ℤ) : WithTop ℤ))
    (matchL : ∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
      L z = Complex.exp (c*z) * ((∏' w : P, if w ∈ E then (D w (adjointPrimePower w z))⁻¹
          else (1-adjointPrimePower w z)⁻¹ * adjointEulerFactor w (adjointNormParam E g w) z) *
          (Complex.Gammaℝ z ^ Fintype.card V *
            adjointGammaFactor (fun v => 2*h k v-1+1) z)))
    (base : adjointInsertionLaw E η ξ s N h α x η₁ W block m μ a g k i D
      (limUnder (𝓝[≠] (1 : ℂ)) (fun z => (z-1)*L z) / Complex.exp c) E)
    (added : adjointInsertionLaw E η ξ s N h α x η₁ W block m μ a g k i D
      (limUnder (𝓝[≠] (1 : ℂ)) (fun z => (z-1)*L z) / Complex.exp c) U) :

    let J := limUnder (𝓝[≠] (1 : ℂ)) (fun z => (z-1)*L z) / Complex.exp c /
      adjointGammaFactor (fun u => 2*h k u-1+1) 1 / (K₀ : ℂ) *
      ∏ w ∈ E, (1-(Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹)⁻¹ *
        D w (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹
    let d := fun T => adjointWeightedMass (wt k) (a k) T i
    let A := adjointNormLocal E g (fun _ => 1)
    let Δ := U \ E
    let JU := J.re / ∏ w ∈ Δ, A w
    let WE := J.re / adjointDeletedTwo E
    let WU := JU / adjointDeletedTwo U
    let ratio := ∏ w ∈ Δ, A w / adjointZetaTwo w
    let cF := adjointFieldConstant C (fun _ : V => Real.pi)
    let target := cF / ∏ u, (↑(2*h k u-1 : ℕ) : ℝ)
    adjointRayValue E (fun u => adjointTraceSq (α k i u)) J ∧
      0 < cF ∧ 0 < d E ∧ 0 < d U ∧ 0 < WE ∧ 0 < WU ∧
      (WE:ℂ) * adjointZetaDen E 0 = J ∧ (WU:ℂ) * adjointZetaDen U 0 = (JU:ℂ) ∧
      d E * WE = target ∧ d U * WU = target ∧ d U / d E = ratio ∧ WE / WU = ratio := by
  intro J d A Δ JU WE WU ratio cF target
  obtain ⟨_,ray,hc,hd,hw,hz,hbase⟩ := adjoint_intrinsic_weight E η v ξ s N h α x η₁
    W block m μ a hm hμ sep g k i same weight D models L c hmer ho matchL base
  have mod : adjointDetModels E (fun w z => D w (adjointPrimePower w z)) := by
    intro w hw
    obtain ⟨I,ρ,Y,f,hi,back,nil,temp,det⟩ := models w hw
    exact ⟨I,ρ,Y,f,hi,back,nil,temp,fun z => det (adjointPrimePower w z)⟩
  obtain ⟨_,_,_,_,applyMV⟩ := adjoint_intrinsic_norm E g ξ s N h α η₁ m μ k i
    (fun u hu => by rw [same]) D mod L c hmer ho matchL
  obtain ⟨B,L',φ,Z,R,v₀,packet,mv⟩ := added
  obtain ⟨J',ray',law'⟩ := adjoint_insert_endpoint E η v ξ s N h α x η₁ K₀ W block m μ
    a hm hμ sep g k i same U hu B L' φ Z R packet (applyMV B U φ Z R v₀ mv)
  have eq := adjoint_ray_value_unique E ray' ray
  rw [eq] at law'
  have pos : 0 < C := adjoint_mv_constant_pos η₀ η₁ (adjoint_complete_two F).1
    (ideal_class_count_normalized F).2.2.1
  have even : ∀ u, Even (wt k u + 1) := by
    intro u
    refine ⟨h k u,?_⟩
    have := weight u
    change 2 * h k u - 1 + 1 = _
    omega
  have ha : (∏ w ∈ Δ, A w) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun w hw' => ?_
    have ne := (mem_sdiff.mp hw').2
    exact (adjoint_enlarge_mass w (g w ne) (A w)
      (adjoint_norm_local_value E g (fun _ => 1) w ne)).2.2.1
  have au : JU * (∏ w ∈ U, A w) = J.re := by
    have one : (∏ w ∈ E, A w) = 1 :=
      prod_eq_one fun w hw' => by simp [A,adjointNormLocal,hw']
    have prod := prod_sdiff hu (f := A)
    rw [one,mul_one] at prod
    rw [← prod]
    exact div_mul_cancel₀ _ ha
  have res := adjoint_normalized_event C (fun _ : V => Real.pi)
    pos (fun _ => Real.pi_pos) ({i} : Finset ι) U (wt k) even mixedTraceChar dF
    (fun w => N w.val) (fun _ w => x w.val i)
    (fun _ => A) (fun _ w hw' => g w (fun he => hw' (hu he)))
    (fun _ u => adjointRealAtOne (wt k u)) (fun _ => a k i) (fun _ => JU) (by
      intro j _
      rw [au]
      exact law') i (mem_singleton_self _)
  obtain ⟨_,_,_,hd',hw',_,hz',hadded⟩ := res
  change 0 < WU at hw'
  change 0 < d E at hd
  change d E * WE = target at hbase
  change d U * WU = target at hadded
  have z (T : Finset P) : (∏ w ∈ T, adjointZetaTwo w) ≠ 0 :=
    (prod_pos fun w _ => zero_lt_one.trans_le (adjoint_two_local w).1).ne'
  have zeta : adjointDeletedTwo E = adjointDeletedTwo U * ∏ w ∈ Δ, adjointZetaTwo w := by
    apply mul_right_cancel₀ (z E)
    unfold Δ
    rw [mul_assoc,prod_sdiff hu,← adjoint_two_factorization,← adjoint_two_factorization]
  have corr : WE = ratio * WU := by
    unfold WE ratio WU JU
    rw [prod_div_distrib,zeta,mul_comm (adjointDeletedTwo U),div_mul_div_comm,
      mul_div_cancel₀ _ ha]
  refine ⟨ray,hc,hd,hd',hw,hw',hz,hz',hbase,hadded,?_,(div_eq_iff hw'.ne').mpr corr⟩
  apply (div_eq_iff hd.ne').mpr
  apply mul_right_cancel₀ hw'.ne'
  rw [hadded,← hbase,corr,← mul_assoc,mul_comm (d E) ratio]

end QuadraticTwists.Hilbert.Hecke
