import HilbertAdjointCarrierMajorant
import HilbertAdjointEndpointNorm
import HilbertWWSatakeTable

/-! §29, lines 6810–6834. Combine the fixed conductor sieve on the
full carrier with a coefficient patch independent of the cutoff.
Transport the unordered adjoint parameters by signed trace agreement.
The weighted error bounds then hold simultaneously on arbitrary
subevents, even with different phases on intermediate sets. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
variable {ι : Type}
variable {F : Type} [Field F] [NumberField F]
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst axisMeas axisInv hHaar
attribute [local instance] trace_product_haar
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F


theorem adjoint_carrier_triple {E : Finset P} {a b : P → ℂˣ}
    {β : P × Fin 3 → ℂ} (matchA : adjointTripleMatch E a β)
    (agree : ∀ w ∉ E, ‖(a w:ℂ)‖ = 1 ∧ ‖(b w:ℂ)‖ = 1 ∧
      (b w:ℂ).re = (a w:ℂ).re) : adjointTripleMatch E b β := by
  intro w hw
  obtain ⟨τ,h₀,h₁,h₂⟩ := matchA w hw
  obtain ⟨ha,hb,he⟩ := agree w hw
  have tr : (b w:ℂ) + (b w:ℂ)⁻¹ = (a w:ℂ) + (a w:ℂ)⁻¹ := by
    rw [ww_unitary_trace _ hb,ww_unitary_trace _ ha,he]
  have root : ((b w:ℂ) - (a w:ℂ)) * ((b w:ℂ) - (a w:ℂ)⁻¹) = 0 := by
    linear_combination (b w:ℂ) * tr + mul_inv_cancel₀ (a w).ne_zero -
      mul_inv_cancel₀ (b w).ne_zero
  rcases mul_eq_zero.mp root with h|h
  · rw [sub_eq_zero.mp h]
    exact ⟨τ,h₀,h₁,h₂⟩
  refine ⟨(Equiv.swap 0 1).trans τ,?_,?_,?_⟩
  · simp [sub_eq_zero.mp h,h₁,inv_pow]
  · simp [sub_eq_zero.mp h,h₀,inv_pow]
  · simpa [Equiv.swap_apply_def] using h₂

/-- Simultaneous restriction only needs matching norms on the
interval of deletion sets seen by this row. -/
theorem adjoint_carrier_restrict {E : Finset P} {c C D R K f : ℝ}
    {q : V → ℝ} {n : V → ℕ} {Y Ω : Finset ι} {a b : ι → Finset P → ℂ}
    (row : adjointWeightedNormRow E c q C D R K f n Y a) (sub : Ω ⊆ Y)
    (eq : ∀ i ∈ Ω, ∀ T, E ⊆ T → T ⊆ adjointCutoff E R → ‖b i T‖^2 = ‖a i T‖^2) :
    adjointWeightedNormRow E c q C D R K f n Ω b := by
  obtain ⟨he,hk,τ,d,L,σ,A,g,B,J,hn,sv,short⟩ := row
  have hm (i) (hi : i ∈ Ω) :
      adjointWeightedMass n b E i = adjointWeightedMass n a E i := by
    simp only [adjointWeightedMass,adjointMass,eq i hi E (Subset.refl _) subset_union_left]
  obtain ⟨pos,mass,ind,sieve,exc⟩ := sv
  refine ⟨he,hk,τ,d,L,σ,A,g,B,J,?_,harmonic_patch_sieve E ?_ hm,?_⟩
  · intro T h ht i hi
    rw [eq i hi T h ht]
    exact hn T h ht i (sub hi)
  · refine ⟨fun i hi => pos i (sub hi),?_,fun i hi => ind i (sub hi),?_,
      fun X hx => exc X (hx.trans sub)⟩
    · exact (sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => pos i hi)).trans mass
    intro U hu y
    exact (sum_le_sum_of_subset_of_nonneg sub
      (fun i hi _ => mul_nonneg (pos i hi) (sq_nonneg _))).trans (sieve U hu y)
  rw [sum_congr (s₂ := Ω) rfl (fun i hi => by rw [hm i hi])]
  exact (sum_le_sum_of_subset_of_nonneg sub
    (fun i hi _ => mul_nonneg (pos i hi) (norm_nonneg _))).trans short

/-- The lift inputs of the joint row, with the triple matched to
the packet parameter before any good data are extended. -/
def adjointCarrierLift {Λ : Type} (E : Finset P) (level : P → ℝ)
    (cuspidal : Λ → Prop) (central : Λ → ℝ → ℂ)
    (conduct : Λ → ℝ) (full : Λ → ℂ → ℂ)
    (H J : ℝ) (h : V → ℕ) (Ω : Finset ι) (a : ι → P → ℂˣ) (Z : ι → ℂ) : Prop :=
  let k := fun v => 2*h v
  ∃ (Χ : Type) (Y : Finset ι) (X : Finset Χ) (lift : ι → Λ) (tw : Χ → ι → ι)
    (β : ι → P × Fin 3 → ℂ),
    (Y.card:ℝ) ≤ H ∧ (X.card:ℝ) ≤ J ∧
    (∀ i ∈ Ω \ Y, ∀ j ∈ Ω \ Y, lift i = lift j → ∃ χ ∈ X, tw χ i = j) ∧
    (∀ i ∈ Ω \ Y, cuspidal (lift i) ∧ (∀ t : ℝ, 0 < t → central (lift i) t = 1) ∧
      (∀ j, j.1 ∈ E → ‖β i j‖ ≤ 1) ∧ adjointTripleMatch E (a i) (β i) ∧
      adjointFullRay (β i) (full (lift i)) ∧
      Z i = full (lift i) 1 * adjointDeletion E (β i) 1 ∧
      ∃ (T : Finset P) (A : P → ℝ) (ε : ℂ) (M u : ℝ),
      E ⊆ T ∧ (∀ w ∈ T, adjointWDRealization (A w) (if w ∈ E then level w else 0)) ∧
      let N := ((NumberField.discr F).natAbs:ℝ)^3 * adjointFiniteCost T A
      conduct (lift i) = N * (∏ v, adjointArchCost 3 (k v)) ∧
      ‖ε‖ = 1 ∧ 1 ≤ N ∧ (∀ s : ℂ, s.re = -1 → full (lift i) s = ε * (N:ℂ)^(1/2 - s) *
        (∏ v, adjointGammaQuotient (k v) s) * full (lift i) (1-s)) ∧
      0 ≤ u ∧ ∀ z : ℂ, -1 < z.re → z.re < 2 → ‖full (lift i) z‖ ≤ M * Real.exp (u * ‖z‖^2))
variable [IsTotallyReal F] [Countable F]
variable (E : Finset (FinitePlace F))
    (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (v : InfinitePlace F)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
    (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
    (N : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
      (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (D : ∀ w, MixedFamily w (N w))
    (x : ∀ w, ι → (N w).D.Ω)
    (l r : FinitePlace F → ℕ)
    (h : ℕ → InfinitePlace F → ℕ) (hh : ∀ k j, 2 ≤ h k j)
    (α : ℕ → ι → FinitePlace F → ℂˣ) (Lfin : ℕ → ι → ℂ → ℂ)
    (ρ : ℕ → ι → Finset (FinitePlace F) → ℂ) (adm : ℕ → ι → Prop)
    (models : ∀ B : ∀ w ∈ E, SpectralTest (N w).D (N w).h,
      let T := fun w hw => { N w with B := B w hw }
      ∀ᶠ k in atTop, harmonicCapShell E T η ξ s (h k) (hh k)
        (fun w _ => x w) (α k) (Lfin k) (fun i U => ‖ρ k i U‖^2)
        (fun i => adm k i ∧ ∀ w ∉ E, ((D w).label (x w i)).1 = 0))
    {Λ : Type} (level : FinitePlace F → ℝ)
    (cuspidal : Λ → Prop) (central : Λ → ℝ → ℂ)
    (conduct : Λ → ℝ) (full : Λ → ℂ → ℂ)
    (c : ℝ) (q : InfinitePlace F → ℝ) (H J : ℝ)
local notation "df" => localExponent (differentIdeal ℤ (𝓞 F))
local notation "wt" => fun k j => 2*h k j-1

include v cover axis ha models in
theorem adjoint_carrier_joint :
    ∃ B W : ℝ, ∀ᶠ k in atTop,
    ∀ (tw : ι → ι) (s₀ : ℕ → Finset ι),
    adjointCarrierBound E l r adm (fun w i => (D w).label (x w i)) tw s₀ →
    let Y := fun j => (s₀ j).image tw
    ∀ (g : ℕ → ι → ∀ w : P, w ∉ E → AdjointGoodData w) (Z : ι → ℂ),
    (∀ i ∈ Y k, ∀ w (hw : w ∉ E), ‖(α k i w:ℂ)‖ = 1 ∧
      ((g k i w hw).α:ℂ).re = (α k i w:ℂ).re) →
    (∀ i ∈ Y k, ((Z i).re : ℂ) = Z i ∧
      adjointEndpointNorm E (g k i) c q (wt k) (Z i) E (Subset.refl _)
        mixedTraceChar df (fun w _ => N w) (fun w _ => x w i) (ρ k i E)) →
    adjointCarrierLift E level cuspidal central conduct full H J (h k) (Y k) (α k) Z →
    let b := fun j i => adjointEdgeProduct E (g j i) (ρ j i E)
    ∀ R, adjointJointInput E level cuspidal central conduct full c q H J B W R
      (h k) (Y k) (harmonicCapPatch Y ρ b k) := by
  obtain ⟨B,W,major⟩ := adjoint_carrier_majorant E η v cover ξ s axis ha N D x
    l r h hh α Lfin ρ adm models
  refine ⟨B,W,?_⟩
  filter_upwards [major] with k hk
  intro tw s₀ bound Y g Z agree base liftData b R
  obtain ⟨p,_,packet⟩ := hk
  obtain ⟨sub,ext⟩ := packet tw s₀ bound
  have matchG (i) (hi : i ∈ Y k) (w : P) (hw : w ∉ E) :
      ‖(α k i w:ℂ)‖ = 1 ∧ ‖(adjointNormParam E (g k i) w:ℂ)‖ = 1 ∧
        (adjointNormParam E (g k i) w:ℂ).re = (α k i w:ℂ).re := by
    rw [adjointNormParam,dif_pos hw]
    exact ⟨(agree i hi w hw).1,(g k i w hw).ha,(agree i hi w hw).2⟩
  obtain ⟨G,keep,ww,dom⟩ := ext (g k) (fun i hi t => (matchG i hi (goodPlace t)
    (fun h' => t.property.2.2.1 ⟨_,h',congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal
        (FinitePlace.maximalIdeal_mk (goodPrime t))⟩)).2.2)
  obtain ⟨Χ,U,X,lift,act,β,hu,hx,fib,data⟩ := liftData
  let T := adjointCutoff E R
  let L := fun w (_ : w ∈ T) => N w
  let σ := fun i w (_ : w ∈ T) => x w i
  have same (i) (hi : i ∈ Y k) : harmonicCapPatch Y ρ b k i = b k i :=
    if_pos hi
  refine ⟨mixedTraceChar,df,L,σ,G,Z,p,adjointWeightedMass (wt k) (ρ k) E,Χ,U,X,lift,act,β,
    ?_,sub,dom _ ?_ _ (Subset.refl _),ww,hu,hx,fib,?_⟩
  · intro i hi
    rw [keep i hi,same i hi]
    exact adjoint_endpoint_joint (base i hi).2 (base i hi).1 L (σ i)
  · intro i hi
    rw [same i hi]
    simp only [b,adjoint_edge_product_base]
  intro i hi
  have hy := (mem_sdiff.mp hi).1
  obtain ⟨hc,ht,hβ,hm,rest⟩ := data i hi
  refine ⟨hc,ht,hβ,?_,rest⟩
  simp only [keep i hy]
  exact adjoint_carrier_triple hm (matchG i hy)

/- The constants and the vanishing error precede the choice of
carrier and of good data. Each event may be chosen after the weight,
with the same bounds even on the exceptional indices. -/
include v cover axis ha models in
theorem adjoint_carrier_rows (family : ℝ → Finset Λ)
    (univLaw : ∀ Q u, u ∈ family Q ↔ cuspidal u ∧
      (∀ t : ℝ, 0 < t → central u t = 1) ∧ conduct u ≤ Q)
    (analytic : ∀ u, cuspidal u → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (B : ℝ) (hB : 0 ≤ B)
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        B * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (hc : 0 < c) (hq : ∀ v, 0 < q v)
    (grow : Tendsto (fun j => ∏ u, 2*(h j u:ℝ)) atTop atTop) :
    ∃ (C D₁ : ℝ) (f : ℝ → ℝ), 0 < C ∧ 0 < D₁ ∧ Tendsto f atTop (𝓝 0) ∧
    ∀ (tw : ι → ι) (s₀ : ℕ → Finset ι),
    adjointCarrierBound E l r adm (fun w i => (D w).label (x w i)) tw s₀ →
    let Y := fun j => (s₀ j).image tw
    ∀ (g : ℕ → ι → ∀ w : P, w ∉ E → AdjointGoodData w) (Z : ℕ → ι → ℂ),
    (∀ᶠ k in atTop, ∀ i ∈ Y k, ∀ w (hw : w ∉ E), ‖(α k i w:ℂ)‖ = 1 ∧
      ((g k i w hw).α:ℂ).re = (α k i w:ℂ).re) →
    (∀ᶠ k in atTop, ∀ i ∈ Y k, ((Z k i).re : ℂ) = Z k i ∧
      adjointEndpointNorm E (g k i) c q (wt k) (Z k i) E (Subset.refl _)
        mixedTraceChar df (fun w _ => N w) (fun w _ => x w i) (ρ k i E)) →
    (∀ᶠ k in atTop, adjointCarrierLift E level cuspidal central conduct full H J
      (h k) (Y k) (α k) (Z k)) →
    let b := fun j i => adjointEdgeProduct E (g j i) (ρ j i E)
    let a := harmonicCapPatch Y ρ b
    ∀ᶠ R in atTop, ∀ᶠ k in atTop,
      let K := ∏ u, 2*(h k u:ℝ)
      adjointWeightedNormRow E c q C D₁ R K (f K) (wt k) (Y k) (a k) ∧
      ∀ Ω ⊆ Y k, ∀ z : ι → Finset P → ℂ,
        (∀ i ∈ Ω, ∀ T, E ⊆ T → T ⊆ adjointCutoff E R → ‖z i T‖^2 = ‖b k i T‖^2) →
        adjointWeightedNormRow E c q C D₁ R K (f K) (wt k) Ω z := by
  obtain ⟨B₀,W,joint⟩ := adjoint_carrier_joint E η v cover ξ s axis ha N D x l r
    h hh α Lfin ρ adm models level cuspidal central conduct full c q H J
  obtain ⟨C,D₁,f,hC,hD,hf,rows⟩ := adjoint_joint_rows (ι:=ι) E level family cuspidal central
    conduct full univLaw analytic B hB tz c q hc hq H J B₀ W
  refine ⟨C,D₁,f,hC,hD,hf,?_⟩
  intro tw s₀ bound Y g Z agree base lifts b a
  have inputs : ∀ᶠ R in atTop, ∀ᶠ k in atTop, adjointJointInput E level cuspidal central
      conduct full c q H J B₀ W R (h k) (Y k) (a k) := by
    apply Eventually.of_forall
    intro R
    filter_upwards [joint,agree,base,lifts] with k hj ht hb hl
    exact hj tw s₀ bound g (Z k) ht hb hl R
  filter_upwards [rows h hh grow Y a inputs] with R hr
  filter_upwards [hr] with k hk
  intro K
  refine ⟨hk,?_⟩
  intro Ω sub z eq
  apply adjoint_carrier_restrict hk sub
  intro i hi T hT ht
  simpa only [a,harmonicCapPatch,if_pos (sub hi)] using eq i hi T hT ht

end QuadraticTwists.Hilbert.Hecke
