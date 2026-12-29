import HilbertHarmonicSelectedPair
import HilbertHarmonicSelectedShells
import HilbertHarmonicSelectedResidue
import HilbertHarmonicSelectedWhittaker
import HilbertHarmonicNormApplication

/-! §29, lines 6722–6739. Apply the quotient norm formula only to the
designated shell vectors. The original adjoint values and exceptional
polynomials determine both the base weight and the paired image data. -/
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

section Pointwise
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


/-- Ordinary quotient identity on one representative and a single
factorization of its Whittaker axis, before comparison with packet factors. -/
def harmonicDesignatedMV (pol : P → ℂ → ℂ) (A : ℂ) (φ : TraceQuotient F → ℂ) : Prop :=
  ∃ (U : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (Z : V → RealPGL → ℂ),
    (∀ᶠ w in cofinite, MixedSphericalTable w (U w) (α k i w)) ∧
    (∀ z : TraceGroup F, whittakerAxis (mixedDomainChar (F:=F) mixedTraceChar) ξ s φ z =
      (∏ᶠ w, U w (z.1 w)) * ∏ v, Z v (z.2 v)) ∧
    (↑(∫ u, ‖φ u‖^2 ∂leftVolume (MonoidHom.range (diagonalPGL F)) η₁) : ℂ) =
      2 * ↑(adjointCompleteTwo F) * ↑(Real.sqrt (absDiscWW F)) * A *
      (∏ v, (↑(∫ y : ℝˣ, ‖Z v (mellinDiag y.val y.ne_zero)‖^2 ∂mixedRealUnitsMeasure) : ℂ) /
        ((Complex.Gammaℝ 1 / Complex.Gammaℝ 2) *
          (Complex.Gammaℝ 2 * Complex.Gammaℂ (↑(2*H k v : ℕ))))) *
      (∏' w, adjointSelectedRatio w (U w) (harmonicMVFactor E α k i pol w) (μ w)) /
      harmonicPoleValue (harmonicCompletedGerm F)

include v hm hμ in
/-- Exceptional agreement only on E suffices even for the enlarged shell. -/
theorem harmonic_vector_source
    (hh : ∀ j, 2 ≤ H k j) (T : Finset P) (sub : E ⊆ T)
    (G : ∀ w : P, w ∉ E → AdjointGoodData w) (agree : ∀ w hw, (G w hw).α = α k i w)
    (pol pol₀ : P → ℂ → ℂ) (keep : ∀ w ∈ E, pol w = pol₀ w)
    (A : ℂ) (a : ℕ → ι → Finset P → ℂ) (B : ∀ w, SpectralTest (N w).D (N w).h)
    (L : ι → ℂ → ℂ) (φ : TraceQuotient F → ℂ)
    (Z : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : V → RealPGL → ℂ)
    (packet : row a B T k L i φ Z R)
    (law : harmonicDesignatedMV E ξ s H α η₁ μ k i pol₀ A φ) :
    harmonicSelectedSource E η ξ s N H α x η₁ W block m μ pol A T k i := by
  obtain ⟨U,Y,tail,expand,mv⟩ := law
  have eq : harmonicMVFactor E α k i pol₀ = harmonicMVFactor E α k i pol := by
    funext w
    by_cases hw : w ∈ E
    · simp only [harmonicMVFactor,if_pos hw,keep w hw]
    simp only [harmonicMVFactor,if_neg hw]
  rw [eq] at mv
  obtain ⟨cont,_,unit,_,fac⟩ := packet.2.1
  refine ⟨a,B,L,φ,Z,R,G,v,packet,agree,?_⟩
  exact (harmonic_selected_whittaker E α k i pol (H k) hh T sub
    (fun w _ => { N w with B := B w }) (fun w _ => x w i) G agree ξ s φ cont Z R fac
    η₀ η₁ unit m μ hm hμ U Y tail expand A mv v).2

include v hm hμ sep in
/-- Pointwise base identity. The target can be any prescribed packet in
the same block, independently of the vector carrying the norm formula. -/
theorem harmonic_selected_weight (hh : ∀ j, 2 ≤ H k j)
    (pol : P → ℂ → ℂ) (R g : ℂ → ℂ)
    (eu : harmonicIndexedEuler E H α k i (harmonicScalarExtension pol) R 0)
    (dg : DifferentiableAt ℂ g 1)
    (fact : ∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
      R z = adjointCompleteZeta F z * (adjointGammaFactor (fun j => 2*H k j) z * g z))
    (src : harmonicSelectedSource E η ξ s N H α x η₁ W block m μ pol
      (g 1 * adjointGammaFactor (fun j => 2*H k j) 1) E k i)
    (a : ℕ → ι → Finset P → ℂ) (B : ∀ w, SpectralTest (N w).D (N w).h)
    (L : ι → ℂ → ℂ) (φ : TraceQuotient F → ℂ)
    (Z : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (Y₀ : V → RealPGL → ℂ)
    (target : row a B E k L i φ Z Y₀) :
    let T := fun w (_ : w ∈ E) => { N w with B := B w }
    let ρ := ttLineCoefficient E T ξ s φ
    let J := g 1 * ∏ w ∈ E, harmonicDenAtOne pol w
    let d := adjointMass (fun _ => ‖ρ‖^2)
      (Real.sqrt (absDiscWW F) * ∏ u, projMass (2*H k u-1)) E
    let W' := J.re / adjointDeletedTwo E
    let cF := adjointFieldConstant C (fun _ : V => Real.pi)
    g 1 ≠ 0 ∧ ‖a k i E‖^2 = ‖ρ‖^2 ∧
    (J.re : ℂ) = J ∧ adjointRayValue E (fun w => adjointTraceSq (α k i w)) J ∧
    0 < cF ∧ 0 < d ∧ 0 < W' ∧ (W' : ℂ) * adjointZetaDen E 0 = J ∧
    d * W' = cF / ∏ u, (↑(2*H k u-1 : ℕ) : ℝ) := by
  obtain ⟨a',B',L',ψ,Y,S,G,j,packet,agree,mv⟩ := src
  have unit (w : P) (hw : w ∉ E) : ‖(α k i w : ℂ)‖ = 1 := by
    rw [← agree w hw]
    exact (G w hw).ha
  have wt : (fun j => 2*H k j-1+1) = (fun j => 2*H k j) := by
    funext j
    have := hh j
    omega
  have ng : adjointGammaFactor (fun j => 2*H k j-1+1) 1 ≠ 0 := (adjoint_arch_pole n₀).2
  rw [wt] at ng mv
  rw [mul_div_cancel_right₀ _ ng] at mv
  obtain ⟨nz,norm,real,ray,_,rest⟩ :=
    harmonic_norm_application E η v ξ s N x H α W block η₁ m μ hm hμ sep k i
      id hh unit (fun _ _ => rfl) G agree pol R g eu dg fact
      a' B' L' ψ Y S packet j mv a B L φ Z Y₀ target
  exact ⟨nz,norm,real,ray,rest⟩

end Pointwise

section Family

open QuadraticTwists.Hilbert.Density
attribute [local instance] projMeas projBorel localPGLMeas localPGLBorel placePGLCompact
  placePGLCountable localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 18000000
set_option maxRecDepth 5000
variable (E : Finset (FinitePlace F)) (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (Y₀ : ∀ w : FinitePlace F, HarmonicKirillovData w)
local notation "L" => (fun w => harmonicKirillovPlace w (Y₀ w))
variable (x : ∀ w, ι → (harmonicKirillovPlace w (Y₀ w)).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (D : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y₀ w)))
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
local notation "adm" => (fun k i => harmonicArchAdmission η (Q i) (H k))
local notation "n₀" => (fun k j => 2*H k j-1)
local notation "α₀" => (fun (_ : ℕ) i w => harmonicClassAlpha w (L w) (D w) (x w i))
local notation "Z" => harmonicCompletedGerm F
local notation "Y" => AdeleRing (𝓞 F) F

local notation "a₁" => (fun i w => harmonicClassFirst w (L w) (D w) (x w i))
local notation "a₂" => (fun i w => harmonicClassSecond w (L w) (D w) (x w i))
local notation "inc" => (fun (G : ι → ℂ → ℂ) T (_ : ℕ) i => harmonicIncomplete T (a₁ i) (a₂ i) (G i))
local notation "W₀" => (fun k => harmonicLevelSum η (n₀ k))

/-- Use the original adjoint functions on the specific translated shell
vectors. The resulting paired rows retain the original family and twist. -/
theorem harmonic_selected_join {Λ : Type}
    (v : InfinitePlace F)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
    (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (box : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
    (η₁ : Measure (TraceGroup F)) [η₁.IsHaarMeasure]
    (m : InfinitePlace F → Measure ℝˣ) [∀ j, (m j).IsHaarMeasure]
    (μ : ∀ w : P, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
    (hm : ∀ j, m j (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) =
      differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w)
    (hh₀ : ∀ k j, 2 ≤ H k j)
    (t : ∀ w, (L w).D.Ω → (L w).D.Ω)
    (r : P → ℕ) (hr : ∀ w ∉ E, r w = 0)
    (χ : mellinClass F →* ℂˣ) (hs : ∀ u, χ u ^ 2 = 1)
    (fc : ∀ y : Yˣ, adjointRayIdele r y → χ (y : mellinClass F) = 1)
    (intertwiner : ∀ v i, (L v).D.X i ≃ₗᵢ[ℂ] (L v).D.X (t v i))
    (inter : ∀ v a (m : InvertibleAt v) (y : Yˣ),
      (∀ j, 0 < (mellinRealUnit j y).val) → (mellinFiniteUnit v y).val = m.val.det →
      (∀ j : P, j ≠ v → mellinFiniteUnit j y = 1) →
      ∀ z, (L v).D.ρ (t v a) ((L v).H.e (projAt v m)) (intertwiner v a z) =
        (χ (y : mellinClass F)).val • intertwiner v a ((L v).D.ρ a ((L v).H.e (projAt v m)) z))
    (N : Ideal (𝓞 F)) (hN : N ≠ 0) (support : ∀ w : P, w.maximalIdeal.asIdeal ∣ N → w ∈ E)
    (γ : P → Bool) (e : P → Option Bool) (d : P → Option ℕ)
    (ρ : ℕ → Finset ι) (tw : ι → ι)
    (original : ∀ k i, i ∈ ρ k ↔ harmonicOriginal E (localExponent N) γ e d adm
        (fun w i => (D w).label (x w i)) (fun w i => (D w).label (t w (x w i))) k i)
    (classes : ∀ k i, adm k i → ∀ w, x w (tw i) = t w (x w i))
    (ht : Function.Involutive tw)
    (cusp : Λ → Prop) (central : Λ → ℝ → ℂ) (cond : Λ → ℝ)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ)
    (criterion : ∀ B u, u ∈ family B ↔ cusp u ∧
      (∀ y : ℝ, 0 < y → central u y = 1) ∧ cond u ≤ B)
    (entire : ∀ B u, u ∈ family B → Differentiable ℂ (full u))
    (pol₀ : ℕ → ι → P → ℂ → ℂ) (other : ℕ → ι → ℂ → ℂ)
    (places : ℕ → ι → Finset P) (cost : ℕ → ι → P → ℝ)
    (lifts : ℕ → ι → Λ)
    (β : Λ → P × Fin 3 → ℂ)
    (satake : ∀ᶠ j in atTop, ∀ i ∈ ρ j, cusp (lifts j i) → ∀ w ∉ E,
      (Matrix.diagonal (fun l => β (lifts j i) (w,l))).charpoly =
        (Matrix.diagonal (harmonicSatakeThree (α₀ j i w))).charpoly)
    (bad₀ : ∀ᶠ j in atTop, ∀ i ∈ ρ j, cusp (lifts j i) → ∀ w ∈ E, ∀ z : ℂ,
      pol₀ j i w z = Polynomial.eval z (Matrix.diagonal (fun l => β (lifts j i) (w,l))).charpoly.reverse)
    (euler : ∀ u, cusp u → adjointFullRay (β u) (full u))
    (parameters₀ : ∀ᶠ k in atTop, ∀ i ∈ ρ k,
      E ⊆ places k i ∧
      (∀ w ∈ places k i, harmonicReciprocalWD χ hs w (cost k i w)
        (if w ∈ E then (localExponent N w : ℝ) else 0) (pol₀ k i w) (pol₀ k (tw i) w) (w ∈ E) (tw i ∈ ρ k)) ∧
      (¬ cusp (lifts k i) → Differentiable ℂ (other k i) ∧
        ∃ β' : P × Fin 3 → ℂ, adjointFullRay β' (other k i) ∧
          (∀ w ∉ E, (Matrix.diagonal (fun l => β' (w,l))).charpoly =
            (Matrix.diagonal (harmonicSatakeThree (α₀ k i w))).charpoly) ∧
          ∀ w ∈ E, ∀ z : ℂ, pol₀ k i w z =
            Polynomial.eval z (Matrix.diagonal (fun l => β' (w,l))).charpoly.reverse))
    (regular : ∀ᶠ j in atTop, ∀ i ∈ ρ j, cusp (lifts j i) →
      ∀ y : ℝ, 0 < y → central (lifts j i) y = 1)
    (R : ℕ → ι → ℂ → ℂ)
    (rankin : ∀ᶠ k in atTop, ∀ i ∈ ρ k,
      (∃ mr : MeromorphicAt (R k (tw i)) 1, mr.order = ((-1:ℤ) : WithTop ℤ)) ∧
      (∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
        R k (tw i) z = adjointCompleteZeta F z *
          (adjointGammaFactor (fun v => 2*H k v) z *
            (if cusp (lifts k i) then full (lifts k i) else other k i) z)))
    (G : ι → ℂ → ℂ)
    (sep : ∀ (_ : ℕ) i j, j ≠ i → ∀ y ∈ Q i, ∀ z ∈ Q j, ⟪y,z⟫_ℂ = 0)
    (cap : adjointCarrierBound E (localExponent N) r adm (fun w i => (D w).label (x w i)) tw ρ)
    (raw : ∀ U : Finset P, E ⊆ U → ∀ B k,
      harmonicBaseRaw U η ξ L x H α₀ W₀ (fun _ => Q) D hh₀ adm (inc G U) B k)
    (a : ℕ → ι → Finset P → ℂ)
    (B : ∀ w, SpectralTest (L w).D (L w).h)
    (φ : Finset P → ℕ → ι → TraceQuotient F → ℂ)
    (Y₁ : Finset P → ℕ → ι → ∀ w : P, LocalPGL (fieldAt w) → ℂ)
    (R₁ : Finset P → ℕ → ι → V → RealPGL → ℂ)
    (shells : ∀ k, ∀ i ∈ (ρ k).image tw,
      ∃ g : ∀ w : P, w ∉ E → AdjointGoodData w,
      (∀ w hw, (g w hw).α = α₀ k i w) ∧
      ∀ U : Finset P, E ⊆ U →
      let coeff := ttLineCoefficient U (fun w _ => { L w with B := B w }) ξ s (φ U k i)
      harmonicRayPacket η ξ s L H α₀ x W₀ (fun _ => Q) a B U k (inc G U k) i
        (φ U k i) (Y₁ U k i) (R₁ U k i) ∧
      coeff ≠ 0 ∧ harmonicCoefficientAt η ξ s L x H α₀ W₀ (fun _ => Q) k i U coeff ∧
      harmonicSelectedTensor U η ξ s L x H α₀ (fun _ => Q) B k i (φ U k i)) :
    let f := fun k i => if cusp (lifts k i) then full (lifts k i) else other k i
    let law := fun U k i =>
      let coeff := ttLineCoefficient U (fun w _ => { L w with B := B w }) ξ s (φ U k (tw i))
      harmonicRayPacket η ξ s L H α₀ x W₀ (fun _ => Q) a B U k (inc G U k) (tw i)
        (φ U k (tw i)) (Y₁ U k (tw i)) (R₁ U k (tw i)) →
      coeff ≠ 0 → harmonicCoefficientAt η ξ s L x H α₀ W₀ (fun _ => Q) k (tw i) U coeff →
      harmonicSelectedTensor U η ξ s L x H α₀ (fun _ => Q) B k (tw i) (φ U k (tw i)) →
      harmonicDesignatedMV E ξ s H α₀ η₁ μ k (tw i) (pol₀ k i)
        (f k i 1 * adjointGammaFactor (fun j => 2*H k j) 1) (φ U k (tw i))
    (∀ᶠ k in atTop, ∀ i ∈ ρ k, law E k i) →
    (∀ᶠ cut in atTop, ∀ᶠ k in atTop, ∀ i ∈ ρ k, law (adjointCutoff E cut) k i) →
    ∃ pol : ℕ → ι → P → ℂ → ℂ,
      (∀ k, ∀ i ∈ ρ k, pol k i = pol₀ k i) ∧
    (∀ᶠ j in atTop, ∀ i ∈ ρ j, cusp (lifts j i) → ∀ w ∈ E, ∀ z : ℂ,
      pol j i w z = Polynomial.eval z (Matrix.diagonal (fun l => β (lifts j i) (w,l))).charpoly.reverse) ∧
    (∀ᶠ k in atTop, ∀ i ∈ ρ k,
      E ⊆ places k i ∧
      (∀ w ∈ places k i, harmonicPairedParameter w (cost k i w)
        (if w ∈ E then (localExponent N w : ℝ) else 0) (pol k i w) (pol k (tw i) w) (w ∈ E)) ∧
      (¬ cusp (lifts k i) → Differentiable ℂ (other k i) ∧
        ∃ β' : P × Fin 3 → ℂ, adjointFullRay β' (other k i) ∧
          (∀ w ∉ E, (Matrix.diagonal (fun l => β' (w,l))).charpoly =
            (Matrix.diagonal (harmonicSatakeThree (α₀ k i w))).charpoly) ∧
          ∀ w ∈ E, ∀ z : ℂ, pol k i w z =
            Polynomial.eval z (Matrix.diagonal (fun l => β' (w,l))).charpoly.reverse)) ∧
    (∀ᶠ k in atTop, ∀ i ∈ ρ k,
      let g := if cusp (lifts k i) then full (lifts k i) else other k i
      harmonicRankinQuotient (R k (tw i)) Z 1 =
        g 1 * adjointGammaFactor (fun v => 2*H k v) 1 ∧ g 1 ≠ 0) ∧
    (∀ᶠ k in atTop, ∀ i ∈ ρ k,
      let coeff := ttLineCoefficient E (fun w _ => { L w with B := B w }) ξ s (φ E k (tw i))
      let J := f k i 1 * ∏ w ∈ E, harmonicDenAtOne (pol₀ k i) w
      let mass := adjointMass (fun _ => ‖coeff‖^2)
        (Real.sqrt (absDiscWW F) * ∏ u, projMass (2*H k u-1)) E
      let weight := J.re / adjointDeletedTwo E
      let cF := adjointFieldConstant
        (adjointMVConstant (Measure.prod (finitePGLHaar F) (Measure.pi η)) η₁
          (adjointCompleteTwo F) (idealClassResidue F)) (fun _ : V => Real.pi)
      ‖a k (tw i) E‖^2 = ‖coeff‖^2 ∧ (J.re : ℂ) = J ∧
      adjointRayValue E (fun w => adjointTraceSq (α₀ k (tw i) w)) J ∧
      0 < cF ∧ 0 < mass ∧ 0 < weight ∧ (weight : ℂ) * adjointZetaDen E 0 = J ∧
      mass * weight = cF / ∏ u, (↑(2*H k u-1 : ℕ) : ℝ)) ∧
    (∀ᶠ cut in atTop, ∀ᶠ j in atTop, ∀ i ∈ (ρ j).image tw,
      ∃ (a : ℕ → ι → Finset (FinitePlace F) → ℂ) (B : ∀ w, SpectralTest (L w).D (L w).h)
        (φ ψ : TraceQuotient F → ℂ)
        (Z₁ Z₂ : ∀ w : FinitePlace F, LocalPGL (fieldAt w) → ℂ)
        (R₁ R₂ : InfinitePlace F → RealPGL → ℂ),
        harmonicRayPacket η ξ s L H α₀ x W₀ (fun _ => Q) a B E j (inc G E j) i φ Z₁ R₁ ∧
        harmonicRayPacket η ξ s L H α₀ x W₀ (fun _ => Q) a B (adjointCutoff E cut) j (inc G (adjointCutoff E cut) j) i ψ Z₂ R₂ ∧
        adjointImageModel E ξ s L H α₀ η₁ m μ j i B cut φ ψ Z₁ Z₂ R₁ R₂) := by
  intro f law first last
  obtain ⟨pol,keep,bad,parameters,quotient,agreement,analytic⟩ :=
    harmonic_selected_residue E η Y₀ x H D Q ξ s η₁ μ hh₀ t r hr χ hs fc intertwiner inter
      N hN support γ e d ρ tw original classes ht cusp central cond family full criterion
      entire pol₀ other places cost lifts β satake bad₀ euler parameters₀ regular R rankin
  let A := fun k i => harmonicRankinQuotient (R k i) Z 1
  have source (U : Finset P) (sub : E ⊆ U) (ordinary : ∀ᶠ k in atTop, ∀ i ∈ ρ k, law U k i) :
      ∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
        harmonicSelectedSource E η ξ s L H α₀ x η₁ W₀ (fun _ => Q) m μ (pol k i) (A k i) U k i := by
    filter_upwards [ordinary,quotient,agreement] with k hm₀ hq he
    intro i hi
    obtain ⟨g,agree,allU⟩ := shells k i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have value : A k (tw j) = f k j 1 * adjointGammaFactor (fun w => 2*H k w) 1 := (hq j hj).1
    rw [value]
    obtain ⟨packet,nonzero,occurs,tensor⟩ := allU U sub
    exact harmonic_vector_source E η v ξ s L x H α₀ W₀ (fun _ => Q) η₁ m μ hm hμ k (tw j)
      (hh₀ k) U sub g agree (pol k (tw j)) (pol₀ k j) (he j hj).1 _ a B (inc G U k)
      (φ U k (tw j)) (Y₁ U k (tw j)) (R₁ U k (tw j)) packet
      (hm₀ j hj packet nonzero occurs tensor)
  have base := source E (Finset.Subset.refl _) first
  refine ⟨pol,keep,bad,parameters,quotient,?_,?_⟩
  · filter_upwards [base,quotient,agreement,analytic,regular,parameters₀,rankin] with
      k hb hq he ha hc hp hrk
    intro i hi
    have hit := mem_image_of_mem tw hi
    obtain ⟨_,_,allU⟩ := shells k (tw i) hit
    have chosen := hb (tw i) hit
    have value : A k (tw i) = f k i 1 * adjointGammaFactor (fun w => 2*H k w) 1 := (hq i hi).1
    rw [value] at chosen
    have dg : DifferentiableAt ℂ (f k i) 1 := by
      by_cases cu : cusp (lifts k i)
      · simp only [f,if_pos cu]
        exact entire (cond (lifts k i)) _ ((criterion _ _).mpr ⟨cu,hc i hi cu,le_rfl⟩) 1
      simp only [f,if_neg cu]
      exact ((hp i hi).2.2 cu).1 1
    obtain ⟨_,weight⟩ := harmonic_selected_weight E η v ξ s L x H α₀ W₀ (fun _ => Q)
      η₁ m μ hm hμ sep k (tw i) (hh₀ k) (pol k (tw i)) (R k (tw i)) (f k i)
      (ha (tw i) hit).1 dg (hrk i hi).2 chosen a B (inc G E k) (φ E k (tw i))
      (Y₁ E k (tw i)) (R₁ E k (tw i)) (allU E (Finset.Subset.refl _)).1
    have prod : (∏ w ∈ E, harmonicDenAtOne (pol k (tw i)) w) =
        ∏ w ∈ E, harmonicDenAtOne (pol₀ k i) w := by
      refine prod_congr rfl fun w hw => ?_
      simp only [harmonicDenAtOne,(he i hi).1 w hw]
    rw [prod] at weight
    exact weight
  refine harmonic_selected_pair E η v cover ξ s axis box L D H hh₀ α₀ adm (localExponent N)
    r x tw ρ (inc G E) η₁ W₀ (fun _ => Q) m μ hm hμ sep cap
    (fun cut => inc G (adjointCutoff E cut))
    (fun b => Eventually.of_forall (raw E (Finset.Subset.refl _) b))
    (Eventually.of_forall fun cut b => Eventually.of_forall (raw _ subset_union_left b))
    pol R A analytic base ?_
  filter_upwards [last] with cut hcut
  exact source (adjointCutoff E cut) subset_union_left hcut

end Family
end QuadraticTwists.Hilbert.Hecke
