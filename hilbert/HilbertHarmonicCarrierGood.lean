import HilbertHarmonicActiveTensor
import HilbertAdjointCarrierActive

/-! §§28–29, lines 6687–6694 and 6731–6748. Choose the entire system of
good data before enlargements. Obtain the original signed parameters
on all selected indices of every available base shell. The system
also works for the normalization of separately chosen enlarged shells.
The completed cuspidal norm identity of Michel–Venkatesh remains external. -/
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

include v cover axis ha in
/-- A total choice even across empty rows and weights without a shell.
There is no assumption that a spherical model exists for an arbitrary
unused parameter. The fallback, if needed, is another selected model. -/
theorem harmonic_carrier_good :
    (∀ (k : ℕ) (B : ∀ w, SpectralTest (N w).D (N w).h) (L : ι → ℂ → ℂ),
      active B E k L → Y k = ∅) ∨
    ∃ g : ℕ → ι → ∀ w : P, w ∉ E → AdjointGoodData w,
      ∀ (k : ℕ) (B : ∀ w, SpectralTest (N w).D (N w).h) (L : ι → ℂ → ℂ),
      active B E k L → ∀ i ∈ Y k, ∀ w hw, (g k i w hw).α = α k i w := by
  let on := fun k i => i ∈ Y k ∧ ∃ B L, active B E k L
  choose ν hν mass using fun w : P => mixed_local_haar_exists w
  letI : ∀ w, (ν w).IsHaarMeasure := hν
  have get (k : ℕ) (i : ι) (hi : on k i) :
      ∃ g : ∀ w : P, w ∉ E → AdjointGoodData w, ∀ w hw, (g w hw).α = α k i w := by
    obtain ⟨mem,B,L,sh⟩ := hi
    let T := fun w (_ : w ∈ E) => { N w with B := B w }
    let DT : ∀ w hw, MixedFamily w (T w hw) := fun w _ =>
      ⟨(D w).label,(D w).x,(D w).family,(D w).unram⟩
    obtain ⟨φ,row⟩ := harmonic_active_tensor E T η v cover ξ s axis ha DT (H k) (hh k)
      (fun w _ => x w) (α k) L (fun j U => ‖a k j U‖^2) _ sh.1
    obtain ⟨ad,test,_⟩ := sh.2 i mem
    exact adjoint_selected_base E T (fun w _ => x w i) ξ s (φ i) (H k) (α k i)
      (L i) (row i ad test).2.1 ν mass
  by_cases ex : ∃ k i, on k i
  · obtain ⟨k₀,i₀,h₀⟩ := ex
    obtain ⟨g₀,_⟩ := get k₀ i₀ h₀
    let g := fun k i => if h : on k i then (get k i h).choose else g₀
    refine Or.inr ⟨g,?_⟩
    intro k B L sh i mem w hw
    have h : on k i := ⟨mem,B,L,sh⟩
    simp only [g,dif_pos h]
    exact (get k i h).choose_spec w hw
  left
  intro k B L sh
  apply Finset.eq_empty_of_forall_not_mem
  exact fun i mem => ex ⟨k,i,mem,B,L,sh⟩


variable (η₁ : Measure (TraceGroup F)) [η₁.IsHaarMeasure] (κ : ℝ)
    (m : InfinitePlace F → Measure ℝˣ) [∀ j, (m j).IsHaarMeasure]
    (μ : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
    (hm : ∀ j, m j (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) =
      differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w)

local notation "C₀" => adjointMVConstant η₀ η₁ (adjointCompleteTwo F) κ

/-- A unit representative and its local factors, with the coefficient
of the carrier identified by the actual shifted evaluation. -/
def harmonicCarrierVector (U : Finset P)
    (B : ∀ w, SpectralTest (N w).D (N w).h) (k : ℕ) (i : ι) (L : ι → ℂ → ℂ)
    (φ : TraceQuotient F → ℂ) (Z : ∀ w : P, LocalPGL (fieldAt w) → ℂ)
    (R : V → RealPGL → ℂ) : Prop :=
  let T := fun w (_ : w ∈ U) => { N w with B := B w }
  Continuous φ ∧
  TTSelectedWhittaker U T (fun w _ => x w i) (α k i) ξ s φ (H k) (L i) ∧
  (∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₀) = 1 ∧
  ‖a k i U‖^2 = ‖ttLineCoefficient U T ξ s φ‖^2 ∧
  adjointEndpointFactors U T (fun w _ => x w i) ξ s φ (wt k) (α k i) Z R

include v cover axis ha hm hμ in
theorem harmonic_carrier_vector (U : Finset P) (h : E ⊆ U)
    (B : ∀ w, SpectralTest (N w).D (N w).h) (k : ℕ) (i : ι) (L : ι → ℂ → ℂ)
    (sh : active B U k L) (hi : i ∈ Y k)
    (g : ∀ w : P, w ∉ E → AdjointGoodData w)
    (matchα : ∀ w hw, (g w hw).α = α k i w) :
    let T := fun w (_ : w ∈ U) => { N w with B := B w }
    ∃ (φ : TraceQuotient F → ℂ) (Z : ∀ w : P, LocalPGL (fieldAt w) → ℂ)
      (R : V → RealPGL → ℂ),
      harmonicCarrierVector η ξ s N x H α a U B k i L φ Z R ∧
      ∀ (v' : V) (J : ℂ) (b : P → ℂ),
        adjointEndpointCompleted E U T g ξ s φ (wt k) η₁ κ m μ v' J b Z R ↔
        (∀ w ∈ E, b w ≠ 0) ∧ (J.re:ℂ) = J ∧
        adjointEndpointNorm E g C₀ (fun _ => Real.pi) (wt k) J U h mixedTraceChar dF
          (fun w _ => N w) (fun w _ => x w i) (a k i U) := by
  intro T
  let DT : ∀ w hw, MixedFamily w (T w hw) := fun w _ =>
    ⟨(D w).label,(D w).x,(D w).family,(D w).unram⟩
  obtain ⟨φ,row⟩ := harmonic_active_tensor U T η v (fun w hw => h (cover w hw)) ξ s axis ha
    DT (H k) (hh k) (fun w _ => x w) (α k) L (fun j A => ‖a k j A‖^2) _ sh.1
  obtain ⟨ad,test,_⟩ := sh.2 i hi
  obtain ⟨cont,sel,unit,coef,_⟩ := row i ad test
  have eq : (fun j => (wt k j+1)/2) = H k := by
    funext j
    have := hh k j
    dsimp
    omega
  obtain ⟨Z,R,fac,prof,spec,tab,_⟩ := adjoint_selected_tensor E U T (fun w _ => x w i)
    g ξ s (φ i) (H k) (α k i) (L i) h (fun w _ => matchα w _) sel
  have hf : adjointEndpointFactors U T (fun w _ => x w i) ξ s (φ i) (wt k) (α k i) Z R := by
    refine ⟨fac,?_,spec,?_⟩
    · intro j y hy
      rw [prof,congrFun eq j]
    intro w hw
    rw [← matchα w (fun hw' => hw (h hw'))]
    exact tab w hw
  refine ⟨φ i,Z,R,⟨cont,sel,unit,coef,hf⟩,?_⟩
  intro v' J b
  rw [adjoint_endpoint_real_iff E U T (fun w _ => x w i) g ξ s (φ i) (wt k)
    η₀ η₁ κ m μ h (α k i) (fun w _ => matchα w _) unit hm hμ (a k i U) coef v' J b Z R hf]
  apply and_congr_right' (and_congr_right' _)
  change adjointEndpointNorm E g C₀ (fun _ => Real.pi) (wt k) J U h mixedTraceChar dF
    T (fun w _ => x w i) (a k i U) ↔ _
  rw [adjoint_endpoint_finite,adjoint_endpoint_finite]


include v cover axis ha hm hμ in
/-- Choose one system on all weights and indices. For each relevant base
index choose the vector before any enlargement. After its completed law,
one may test a separately selected vector at any available enlargement,
with its own test, incomplete standard function and exceptional factors.
The incomplete adjoint value J stays fixed. -/
theorem harmonic_carrier_system
    (B : ∀ w, SpectralTest (N w).D (N w).h) (L : ℕ → ι → ℂ → ℂ)
    (base : ∀ᶠ k in atTop, active B E k (L k)) :
    (∀ᶠ k in atTop, Y k = ∅) ∨
    ∃ g : ℕ → ι → ∀ w : P, w ∉ E → AdjointGoodData w,
    ∀ᶠ k in atTop, ∀ i ∈ Y k,
      (∀ w hw, (g k i w hw).α = α k i w) ∧
      ∃ (φ : TraceQuotient F → ℂ) (Z : ∀ w : P, LocalPGL (fieldAt w) → ℂ)
        (R : V → RealPGL → ℂ),
        harmonicCarrierVector η ξ s N x H α a E B k i (L k) φ Z R ∧
        ∀ (v₀ : V) (J : ℂ) (b : P → ℂ),
        adjointEndpointCompleted E E (fun w _ => { N w with B := B w })
          (g k i) ξ s φ (wt k) η₁ κ m μ v₀ J b Z R →
        (∀ w ∈ E, b w ≠ 0) ∧ (J.re:ℂ) = J ∧
        adjointEndpointNorm E (g k i) C₀ (fun _ => Real.pi) (wt k) J E (Finset.Subset.refl _)
          mixedTraceChar dF (fun w _ => N w) (fun w _ => x w i) (a k i E) ∧
        ∀ (U : Finset P), E ⊆ U →
          ∀ (B' : ∀ w, SpectralTest (N w).D (N w).h) (L' : ι → ℂ → ℂ),
          active B' U k L' →
          ∃ (χ : TraceQuotient F → ℂ) (Z' : ∀ w : P, LocalPGL (fieldAt w) → ℂ)
            (R' : V → RealPGL → ℂ),
            harmonicCarrierVector η ξ s N x H α a U B' k i L' χ Z' R' ∧
            ∀ (v₁ : V) (b' : P → ℂ),
              adjointEndpointCompleted E U (fun w _ => { N w with B := B' w })
                (g k i) ξ s χ (wt k) η₁ κ m μ v₁ J b' Z' R' ↔
              (∀ w ∈ E, b' w ≠ 0) ∧
              ‖adjointEdgeProduct E (g k i) (a k i E) U‖^2 = ‖a k i U‖^2 := by
  rcases harmonic_carrier_good E η v cover ξ s axis ha N D x H hh α W block adm a Y with
    empty | ⟨g,good⟩
  · exact Or.inl (base.mono fun k hk => empty k B (L k) hk)
  refine Or.inr ⟨g,?_⟩
  filter_upwards [base] with k hk
  intro i hi
  have eq := good k B (L k) hk i hi
  obtain ⟨φ,Z,R,vec,law⟩ := harmonic_carrier_vector E η v cover ξ s axis ha N D x H hh α
    W block adm a Y η₁ κ m μ hm hμ E (Finset.Subset.refl _) B k i (L k) hk hi (g k i) eq
  refine ⟨eq,φ,Z,R,vec,?_⟩
  intro v₀ J b h
  obtain ⟨hb,hj,hn⟩ := (law v₀ J b).mp h
  refine ⟨hb,hj,hn,?_⟩
  intro U sub B' L' sh
  obtain ⟨χ,Z',R',vec',law'⟩ := harmonic_carrier_vector E η v cover ξ s axis ha N D x H hh α
    W block adm a Y η₁ κ m μ hm hμ U sub B' k i L' sh hi (g k i) eq
  refine ⟨χ,Z',R',vec',?_⟩
  intro v₁ b'
  rw [law' v₁ J b',adjoint_endpoint_iff hn sub,and_iff_right hj]

end QuadraticTwists.Hilbert.Hecke
