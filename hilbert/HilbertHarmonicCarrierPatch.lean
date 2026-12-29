import HilbertHarmonicCarrierGood
import HilbertAdjointEndpointTrace

/-! §§28–29, lines 6687–6694 and 6731–6748. A single completed
Michel–Venkatesh law at each active endpoint suffices. The vectors,
exceptional factors and good models can be chosen independently.
The product replacement is fixed before the test and cutoff. -/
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
attribute [local instance] trace_product_haar trace_product_right
variable {ι : Type}
attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst axisMeas axisInv hHaar
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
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
    (H : ℕ → InfinitePlace F → ℕ) (hh : ∀ k j, 2 ≤ H k j)
    (α : ℕ → ι → FinitePlace F → ℂˣ)
    (W : ℕ → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (block : ℕ → ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (adm : ℕ → ι → Prop) (a : ℕ → ι → Finset (FinitePlace F) → ℂ)
    (Y : ℕ → Finset ι)
local notation "active" => adjointCarrierShell η ξ s N D x H hh α W block adm a Y
local notation "Γ" => MonoidHom.range (diagonalPGL F)
local notation "η₀" => Measure.prod (finitePGLHaar F) (Measure.pi η)
local notation "dF" => localExponent (differentIdeal ℤ (𝓞 F))
local notation "wt" => fun k j => 2 * H k j - 1

variable (η₁ : Measure (TraceGroup F)) [η₁.IsHaarMeasure] (κ : ℝ)
    (m : InfinitePlace F → Measure ℝˣ) [∀ j, (m j).IsHaarMeasure]
    (μ : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
    (hm : ∀ j, m j (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) =
      differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w)

local notation "C₀" => adjointMVConstant η₀ η₁ (adjointCompleteTwo F) κ

/-- One compatible witness for the completed norm law. Only the squared
traces are prescribed on the good models used by this witness. -/
def harmonicCarrierCompleted (U : Finset P) (k : ℕ) (i : ι) (L : ι → ℂ → ℂ) (J : ℂ) : Prop :=
  ∃ (B : ∀ w, SpectralTest (N w).D (N w).h) (φ : TraceQuotient F → ℂ)
    (Z : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : V → RealPGL → ℂ)
    (G : ∀ w : P, w ∉ E → AdjointGoodData w) (v₀ : V) (b : P → ℂ),
    harmonicCarrierVector η ξ s N x H α a U B k i L φ Z R ∧
    (∃ f : block k i, ⇑f.val =ᵐ[traceVolume (finitePGLHaar F) η] φ) ∧
    (∀ w hw, adjointTraceSq (G w hw).α = adjointTraceSq (α k i w)) ∧
    adjointEndpointCompleted E U (fun w _ => { N w with B := B w })
      G ξ s φ (wt k) η₁ κ m μ v₀ J b Z R

local notation "law" => harmonicCarrierCompleted E η ξ s N x H α block a η₁ κ m μ

omit [ξ.IsAddHaarMeasure] [ξ.Regular] in
include v hm hμ in
theorem harmonic_carrier_law (U : Finset P) (h : E ⊆ U)
    (k : ℕ) (i : ι) (L : ι → ℂ → ℂ)
    (g : ∀ w : P, w ∉ E → AdjointGoodData w)
    (matchα : ∀ w hw, (g w hw).α = α k i w) (J : ℂ) :
    law U k i L J ↔ (J.re : ℂ) = J ∧
      adjointEndpointNorm E g C₀ (fun _ => Real.pi) (wt k) J U h mixedTraceChar dF
        (fun w _ => N w) (fun w _ => x w i) (a k i U) ∧
      ∃ (B : ∀ w, SpectralTest (N w).D (N w).h) (φ : TraceQuotient F → ℂ)
        (Z : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : V → RealPGL → ℂ),
        harmonicCarrierVector η ξ s N x H α a U B k i L φ Z R ∧
        ∃ f : block k i, ⇑f.val =ᵐ[traceVolume (finitePGLHaar F) η] φ := by
  constructor
  · rintro ⟨B',φ,Z,R,G,v₀,b,vec,mem,matchG,eq⟩
    let T := fun w (_ : w ∈ U) => { N w with B := B' w }
    obtain ⟨_,_,unit,coef,fac⟩ := id vec
    have same : ∀ w hw, adjointTraceSq (G w hw).α = adjointTraceSq (g w hw).α :=
      fun w hw => by rw [matchG,matchα]
    have e := (adjoint_trace_completed G g T ξ s φ (wt k) η₁ κ m μ same v₀ J b Z R).mp eq
    obtain ⟨_,hj,norm⟩ := (adjoint_endpoint_real_iff E U T (fun w _ => x w i) g ξ s φ
      (wt k) η₀ η₁ κ m μ h (α k i) (fun w _ => matchα w _) unit hm hμ (a k i U)
      coef v₀ J b Z R fac).mp e
    refine ⟨hj,?_,B',φ,Z,R,vec,mem⟩
    change adjointEndpointNorm E g C₀ (fun _ => Real.pi) (wt k) J U h mixedTraceChar dF
      T (fun w _ => x w i) (a k i U) at norm
    rw [adjoint_endpoint_finite] at norm ⊢
    exact norm
  rintro ⟨hj,norm,B,φ,Z,R,vec,mem⟩
  refine ⟨B,φ,Z,R,g,v,fun _ => 1,vec,mem,fun w hw => by rw [matchα],?_⟩
  let T := fun w (_ : w ∈ U) => { N w with B := B w }
  obtain ⟨_,_,unit,coef,fac⟩ := vec
  refine (adjoint_endpoint_real_iff E U T (fun w _ => x w i) g ξ s φ (wt k) η₀ η₁ κ m μ h
    (α k i) (fun w _ => matchα w _) unit hm hμ (a k i U) coef v J (fun _ => 1) Z R fac).mpr
    ⟨fun _ _ => one_ne_zero,hj,?_⟩
  change adjointEndpointNorm E g C₀ (fun _ => Real.pi) (wt k) J U h mixedTraceChar dF
    T (fun w _ => x w i) (a k i U)
  rw [adjoint_endpoint_finite] at norm ⊢
  exact norm

variable (l r : FinitePlace F → ℕ) (tw : ι → ι) (s₀ : ℕ → Finset ι)
    (bound : adjointCarrierBound E l r adm (fun w i => (D w).label (x w i)) tw s₀)
    (sel : ∀ k i U, (∃ z, harmonicCoefficientAt η ξ s N x H α W block k i U z) → harmonicCoefficientAt η ξ s N x H α W block k i U (a k i U))
    (zero : ∀ k i U, (¬ ∃ z, harmonicCoefficientAt η ξ s N x H α W block k i U z) → a k i U = 0)
local notation "carrier" => fun k => Finset.image tw (s₀ k)

include v cover axis ha bound sel zero hm hμ in
theorem harmonic_carrier_patch
    (L₀ : ℕ → ι → ℂ → ℂ) (L₁ : ℝ → ℕ → ι → ℂ → ℂ)
    (large : ∀ᶠ R in atTop, ∀ B : ∀ w ∈ adjointCutoff E R, SpectralTest (N w).D (N w).h,
      let T := fun w hw => { N w with B := B w hw }
      ∀ᶠ k in atTop, harmonicCapShell (adjointCutoff E R) T η ξ s (H k) (hh k)
        (fun w _ => x w) (α k) (L₁ R k) (fun i U => ‖a k i U‖^2)
        (fun i => adm k i ∧ ∀ w ∉ adjointCutoff E R, ((D w).label (x w i)).1 = 0))
    (base : ∀ B : ∀ w ∈ E, SpectralTest (N w).D (N w).h,
      let T := fun w hw => { N w with B := B w hw }
      ∀ᶠ k in atTop, harmonicCapShell E T η ξ s (H k) (hh k)
        (fun w _ => x w) (α k) (L₀ k) (fun i U => ‖a k i U‖^2)
        (fun i => adm k i ∧ ∀ w ∉ E, ((D w).label (x w i)).1 = 0))
    (J : ℕ → ι → ℂ)
    (smallMV : ∀ᶠ k in atTop, ∀ i ∈ carrier k, law E k i (L₀ k) (J k i))
    (bigMV : ∀ᶠ R in atTop, ∀ᶠ k in atTop, ∀ i ∈ carrier k,
      law (adjointCutoff E R) k i (L₁ R k) (J k i)) :
    (∀ᶠ k in atTop, carrier k = ∅) ∨
    ∃ g : ℕ → ι → ∀ w : P, w ∉ E → AdjointGoodData w,
    let b := fun j i => adjointEdgeProduct E (g j i) (a j i E)
    let d := harmonicCapPatch carrier a b
    (∀ᶠ k in atTop, ∀ i ∈ carrier k,
      (∀ w (hw : w ∉ E), ‖(α k i w:ℂ)‖ = 1 ∧ (g k i w hw).α = α k i w) ∧
      ((J k i).re:ℂ) = J k i ∧
      adjointEndpointNorm E (g k i) C₀ (fun _ => Real.pi) (wt k) (J k i) E
        (Finset.Subset.refl _) mixedTraceChar dF (fun w _ => N w) (fun w _ => x w i)
        (a k i E)) ∧
    (∀ᶠ R in atTop, ∀ᶠ k in atTop, ∀ i ∈ carrier k,
      ‖b k i (adjointCutoff E R)‖^2 = ‖a k i (adjointCutoff E R)‖^2) ∧
    (∀ k i, i ∉ carrier k → d k i = a k i) ∧
    (∀ᶠ R in atTop, ∀ B : ∀ w ∈ adjointCutoff E R, SpectralTest (N w).D (N w).h,
      let T := fun w hw => { N w with B := B w hw }
      ∀ᶠ k in atTop, harmonicCapShell (adjointCutoff E R) T η ξ s (H k) (hh k)
        (fun w _ => x w) (α k) (L₁ R k) (fun i U => ‖d k i U‖^2)
        (fun i => adm k i ∧ ∀ w ∉ adjointCutoff E R, ((D w).label (x w i)).1 = 0)) := by
  obtain ⟨B,_,small,_,_⟩ := adjoint_carrier_active E η v cover ξ s axis ha N D x H hh α
    W block adm a l r tw s₀ bound sel zero L₀ L₁ large base
  rcases harmonic_carrier_good E η v cover ξ s axis ha N D x H hh α W block adm a carrier with
    empty | ⟨g,good⟩
  · exact Or.inl (small.mono fun k hk => empty k B (L₀ k) hk)
  refine Or.inr ⟨g,?_⟩
  intro b d
  have start : ∀ᶠ k in atTop, ∀ i ∈ carrier k,
      (∀ w (hw : w ∉ E), ‖(α k i w:ℂ)‖ = 1 ∧ (g k i w hw).α = α k i w) ∧
      ((J k i).re:ℂ) = J k i ∧
      adjointEndpointNorm E (g k i) C₀ (fun _ => Real.pi) (wt k) (J k i) E
        (Finset.Subset.refl _) mixedTraceChar dF (fun w _ => N w) (fun w _ => x w i)
        (a k i E) := by
    filter_upwards [small,smallMV] with k sh mv
    intro i hi
    have same := good k B (L₀ k) sh i hi
    obtain ⟨hj,hn,_⟩ := (harmonic_carrier_law E η v ξ s N x H α block a η₁ κ m μ hm hμ E
      (Finset.Subset.refl _) k i (L₀ k) (g k i) same (J k i)).mp (mv i hi)
    exact ⟨fun w hw => ⟨by rw [← same w hw]; exact (g k i w hw).ha,same w hw⟩,hj,hn⟩
  have finish : ∀ᶠ R in atTop, ∀ᶠ k in atTop, ∀ i ∈ carrier k,
      ‖b k i (adjointCutoff E R)‖^2 = ‖a k i (adjointCutoff E R)‖^2 := by
    filter_upwards [bigMV] with R hR
    filter_upwards [start,hR] with k hk mv
    intro i hi
    obtain ⟨same,_,hn⟩ := hk i hi
    have en := (harmonic_carrier_law E η v ξ s N x H α block a η₁ κ m μ hm hμ
      (adjointCutoff E R) Finset.subset_union_left k i (L₁ R k) (g k i)
      (fun w hw => (same w hw).2) (J k i)).mp (mv i hi)
    exact (adjoint_endpoint_iff hn Finset.subset_union_left (fun w _ => N w)
      (fun w _ => x w i) (a k i (adjointCutoff E R))).mp en.2.1
  refine ⟨start,finish,fun k i hi => if_neg hi,?_⟩
  filter_upwards [large,finish] with R model eq
  intro C T
  filter_upwards [model C,eq] with k sh hk
  refine harmonic_shell_replace (adjointCutoff E R) T η ξ s (H k) (hh k) (fun w _ => x w)
    (α k) (L₁ R k) _ (fun i U => ‖a k i U‖^2) _ sh ?_
  intro i _ _
  by_cases hi : i ∈ carrier k
  · simp only [d,harmonicCapPatch,if_pos hi]
    exact hk i hi
  simp only [d,harmonicCapPatch,if_neg hi]

end QuadraticTwists.Hilbert.Hecke
