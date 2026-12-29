import HilbertHarmonicTwistedNorm
import HilbertHarmonicFixedRay

/-! §22, 5057–5071 and §29, 6722–6739. Fixed lifts and the
Michel–Venkatesh norm (2.2)–(2.5), Lemma 2.2.3, cited in v1. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 200000

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar projMeas projBorel


attribute [local instance] localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace F
local notation "m₀" => finitePGLHaar F



section Norm
local notation "V" => InfinitePlace F
local notation "Γ" => MonoidHom.range (diagonalPGL F)
local notation "ψ" => mixedDomainChar (F:=F) mixedTraceChar
variable (E : Finset (FinitePlace F))
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
  (ξ : Measure (AdeleRing (𝓞 F) F)) (s : Set (AdeleRing (𝓞 F) F))
  (H : ℕ → InfinitePlace F → ℕ) (α : ℕ → ι → FinitePlace F → ℂˣ)
  (η₁ : Measure (TraceGroup F))
  (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
  (m : InfinitePlace F → Measure ℝˣ) (μ : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ)
  (k : ℕ) (i : ι) (pol : FinitePlace F → ℂ → ℂ) (f Z : ℂ → ℂ)

def harmonicMVFactor (w : P) : ℂ :=
  let r := (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹
  let a := (α k i w : ℂ)
  if w ∈ E then (pol w r)⁻¹ else
    (1-a^2*r)⁻¹ * (1-(a^2)⁻¹*r)⁻¹ * (1-r)⁻¹

def harmonicExplicitMV : Prop :=
  ∀ (φ : TraceQuotient F → ℂ) (W : ∀ w : P, LocalPGL (fieldAt w) → ℂ)
    (Y : V → RealPGL → ℂ),
    Continuous φ → (∃ g : Q i, ⇑g.val =ᵐ[traceVolume (finitePGLHaar F) η] φ) →
    (∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₁) ≠ 0 →
    (∀ᶠ w in cofinite, MixedSphericalTable w (W w) (α k i w)) →
    (∀ z : TraceGroup F,
      (∫ x in s, conj (ψ x) * φ (leftProjection Γ (axisUnipotent x * z)) ∂ξ) =
        (∏ᶠ w, W w (z.1 w)) * ∏ v, Y v (z.2 v)) →
    (↑(∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₁) : ℂ) =
      2 * ↑(adjointCompleteTwo F) * ↑(Real.sqrt (absDiscWW F)) *
      (f 1 * ∏ v, Complex.Gammaℝ 2 * Complex.Gammaℂ (↑(2*H k v : ℕ))) *
      (∏ v, (↑(∫ y : ℝˣ, ‖Y v (mellinDiag y.val y.ne_zero)‖^2 ∂m v) : ℂ) /
        ((Complex.Gammaℝ 1 / Complex.Gammaℝ 2) *
        (Complex.Gammaℝ 2 * Complex.Gammaℂ (↑(2*H k v : ℕ))))) *
      (∏' w : P, let r := (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹
        (↑(∫ y : (fieldAt w)ˣ, ‖W w (shiftAt w y.val y.ne_zero)‖^2 ∂μ w) : ℂ) /
          (↑((1-r)⁻¹ : ℝ) * harmonicMVFactor E α k i pol w / ↑((1-r^2)⁻¹ : ℝ))) /
      limUnder (𝓝[≠] (1:ℂ)) (fun z => (z-1)*Z z)

omit [∀ j, (η j).IsHaarMeasure] in
theorem harmonic_explicit_mv (hh : ∀ j, 2 ≤ H k j)
    (mz : MeromorphicAt Z 1) (pole : mz.order = ((-1:ℤ) : WithTop ℤ))
    (zeta : ∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
      Z z = ttDeletedZeta (F:=F) ∅ z * Complex.Gammaℝ z ^ Fintype.card V)
    (mv : harmonicExplicitMV E η ξ s H α η₁ Q m μ k i pol f Z) :
    harmonicGlobalMV η ξ s H α η₁ (fun _ => Q) m μ k i
      (harmonicFullLocal E α k i pol)
      (f 1 * adjointGammaFactor (fun v => 2*H k v-1+1) 1) := by
  intro φ W Y cont rep nz tail fac
  have h := mv φ W Y cont rep nz tail fac
  rw [harmonic_zeta_normalization Z mz pole zeta] at h
  have ne : (idealClassResidue F : ℂ) ≠ 0 := by
    exact_mod_cast (ideal_class_count_normalized F).2.2.1.ne'
  have eq (w : P) : harmonicFullLocal E α k i pol w = harmonicMVFactor E α k i pol w := by
    simp only [harmonicFullLocal,harmonicMVFactor,harmonicDenAtOne,adjointEulerFactor,
      goodEuler,adjointPrimePower,Complex.cpow_neg_one]
  have sh (v : V) : 1 + (↑(2*H k v-1+1:ℕ) : ℂ) - 1 = ↑(2*H k v:ℕ) := by
    rw [show 2*H k v-1+1 = 2*H k v from by have := hh v; omega]
    ring
  rw [(adjoint_complete_two F).2]
  simp only [adjointGammaFactor,sh,one_add_one_eq_two,adjointSelectedRatio,adjointZetaOne,
    adjointZetaTwo,eq]
  exact (eq_div_iff ne).mp h

end Norm

variable (E : Finset (FinitePlace F)) (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (Y₀ : ∀ w : FinitePlace F, HarmonicKirillovData w)
local notation "L" => (fun w => harmonicKirillovPlace w (Y₀ w))
variable (x : ∀ w, ι → (harmonicKirillovPlace w (Y₀ w)).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (D : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y₀ w)))
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
local notation "adm" => (fun k i => harmonicArchAdmission η (Q i) (H k))
local notation "n₀" => (fun k j => 2*H k j-1)
local notation "α₀" => (fun (_ : ℕ) i w => harmonicClassAlpha w (L w) (D w) (x w i))
local notation "a₁" => (fun i w => harmonicClassFirst w (L w) (D w) (x w i))
local notation "a₂" => (fun i w => harmonicClassSecond w (L w) (D w) (x w i))
local notation "Y" => AdeleRing (𝓞 F) F

set_option quotPrecheck false
local notation "q₀" => (fun w : FinitePlace F => Ideal.absNorm w.maximalIdeal.asIdeal)
local notation "Δ" => (NumberField.discr F : ℝ)
local notation "k₀" => (fun k j => 2 * H k j)

local notation "Xχ" => (mellinClass F →* ℂˣ)

theorem harmonic_fixed_norm
    (hh₀ : ∀ k j, 2 ≤ H k j)
    (hK : Tendsto (fun n => ∏ j, 2*(H n j:ℝ)) atTop atTop)
    (t : ∀ w, (L w).D.Ω → (L w).D.Ω)
    (r : P → ℕ) (hr : ∀ w ∉ E, r w = 0)
    (χ : mellinClass F →* ℂˣ) (hs : ∀ u, χ u ^ 2 = 1)
    (fc : ∀ y : Yˣ, adjointRayIdele r y → χ (y : mellinClass F) = 1)
    (V : ∀ v i, (L v).D.X i ≃ₗᵢ[ℂ] (L v).D.X (t v i))
    (inter : ∀ v a (m : InvertibleAt v) (y : Yˣ),
      (∀ j, 0 < (mellinRealUnit j y).val) → (mellinFiniteUnit v y).val = m.val.det →
      (∀ j : P, j ≠ v → mellinFiniteUnit j y = 1) →
      ∀ z, (L v).D.ρ (t v a) ((L v).H.e (projAt v m)) (V v a z) =
        (χ (y : mellinClass F)).val • V v a ((L v).D.ρ a ((L v).H.e (projAt v m)) z))
    (sep : ∀ v i b, ∀ T : (L v).D.X i ≃ₗᵢ[ℂ] (L v).D.X b,
      (∀ g z, (L v).D.ρ b g (T z) = T ((L v).D.ρ i g z)) → i = b)
    (exh : ∀ w, harmonicExhaustiveTemperedDual w (L w))
    (fell : ∀ w i, harmonicFell (L w).D i)
    (irr : ∀ w i, harmonicHilbertIrred (L w).D i)
    (bls : ∀ w i, ((D w).label (t w i)).1 ≤ max ((D w).label i).1 (2*r w))
    (N : Ideal (𝓞 F)) (hN : N ≠ 0) (support : ∀ w : P, w.maximalIdeal.asIdeal ∣ N → w ∈ E)
    (γ : P → Bool) (e : P → Option Bool) (d : P → Option ℕ)
    (compat : ∀ w ∈ E, ∃ a, ((D w).label a).1 = localExponent N w ∧
      harmonicPrescribe γ e d w ((D w).label (t w a)) ((D w).label a))
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) (ρ₀ : Measure ℝˣ)
    [∀ w, (ν w).IsHaarMeasure] [ρ₀.IsHaarMeasure]
    (μ₀ : Measure (AdeleRing (𝓞 F) F)ˣ) [μ₀.IsHaarMeasure]
    (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : μ₀ (mixedIdeleStd F) = (∏ _v : InfinitePlace F, ρ₀ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
    (hρ₀ : ρ₀ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (v : InfinitePlace F)
    (u : Set (AdeleRing (𝓞 F) F)ˣ) (hu₀ : IsAddFundamentalDomain (Additive Fˣ) u μ₀)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
    (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha₀ : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
    (η₁ : Measure (TraceGroup F)) [η₁.IsHaarMeasure]
    (m : InfinitePlace F → Measure ℝˣ) [∀ j, (m j).IsHaarMeasure]
    (μ : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
    (hm₁ : ∀ j, m j (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) =
      differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w)
    (spec : HarmonicSpectrum (traceRight m₀ η) (harmonicCuspSpace m₀ η ξ s) Q)
    (ram : ∀ k i, adm k i → {w | ((D w).label (x w i)).1 ≠ 0}.Finite)
    (prod : ∀ T : Finset P, E ⊆ T → ∀ k i, adm k i →
      (∀ w ∉ T, ((D w).label (x w i)).1 = 0) → harmonicProductDisk T η Y₀ x H D Q k i)
    (principal : ∀ w ∉ E, ∀ β : ℂˣ,
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) →
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ)⁻¹ →
      ∀ W : Submodule ℂ (LocalPGL (fieldAt w) → ℂ), W ≠ ⊥ →
      (∀ f ∈ W, harmonicSmoothInduced w β f) →
      (∀ g : LocalPGL (fieldAt w), ∀ f ∈ W, (fun x => f (x*g)) ∈ W) →
      ∀ f, harmonicSmoothInduced w β f → f ∈ W)
    (ind : ∀ w ∉ E, harmonicUnitaryInductionCriterion w (harmonicKirillovPlace w (Y₀ w)))
    (bern : ∀ w : P, harmonicBernsteinBound w)

    (dim : ∀ k, ∀ J : Ideal (𝓞 F), J ≠ 0 → FiniteDimensional ℂ
      (KLFixed η (harmonicArchSpace η (n₀ k)) J))
    (model : ∀ k j, harmonicDiskModel (η j) (n₀ k j))
    :
    let c := localExponent N
    let K := fun n => ∏ j, 2*(H n j:ℝ)
    let phase := fun k => (∏ j, (-1:ℝ)^(H k j)) * (∏ w ∈ E, labelSign (γ w))
    let positive := fun k => phase k = 1
    ∃ (ρ : ℕ → Finset ι) (tw : ι → ι) (f₀ : TraceQuotient F → ℂ)
      (U : Lp ℂ 2 (traceVolume m₀ η) ≃ₗᵢ[ℂ] Lp ℂ 2 (traceVolume m₀ η)),
      (∀ k i, i ∈ ρ k ↔ harmonicOriginal E c γ e d adm
        (fun w i => (D w).label (x w i)) (fun w i => (D w).label (t w (x w i))) k i) ∧
      Function.Involutive tw ∧ Function.Involutive U ∧ Continuous f₀ ∧
      (∀ i z, U z ∈ Q (tw i) ↔ z ∈ Q i) ∧
      (∀ z, ∀ᵐ y ∂traceVolume m₀ η, U z y = f₀ y * z y) ∧
      (∀ y : Yˣ, f₀ (leftProjection (diagonalPGL F).range (mellinRepresentative y)) =
        (χ (y : mellinClass F)).val) ∧
      (∀ k i, adm k i ↔ adm k (tw i)) ∧
      (∀ k i, adm k i → ∀ w, x w (tw i) = t w (x w i)) ∧
      (∀ k i, i ∈ ρ k ↔ harmonicSelected E c γ e d adm
        (fun w i => (D w).label (x w i)) (fun w i => (D w).label (t w (x w i))) k (tw i)) ∧
      (∀ k, ∀ i ∈ ρ k,
        let B := fun w => (D w).label (x w (tw i))
        0 < harmonicStandardConductor Δ q₀ B ∧
        harmonicStandardRoot (k₀ k) B = (phase k : ℂ) ∧
        ∀ G : ℂ → ℂ, harmonicStandardFE Δ q₀ (k₀ k) B G →
          phase k = -1 → G (1/2) = 0) ∧
      ∀ (_mult : ∀ k, ∀ i ∈ ρ k, ∀ j ∈ ρ k, (∀ w, x w i = x w j) → i = j),
      ∀ (G : ι → ℂ → ℂ),
      ∀ (K₀ : Xχ → Type) [∀ e, Field (K₀ e)] [∀ e, NumberField (K₀ e)]
        [∀ a, Algebra F (K₀ a)],
      ∃ (T : ∀ a, Finset (FinitePlace (K₀ a))) (modulus : ∀ a, FinitePlace (K₀ a) → ℕ),
      (∀ a, ∀ u ∉ T a, modulus a u = 0) ∧
      (∀ a u, u ∈ T a ↔ ∃ v ∈ E,
        u.maximalIdeal.asIdeal ∣ v.maximalIdeal.asIdeal.map (algebraMap (𝓞 F) (𝓞 (K₀ a)))) ∧
      (∀ a u, modulus a u = 2 * localExponent N (harmonicBelow F (K₀ a) u)) ∧

      ∃ X : Finset Xχ, 1 ∈ X ∧
      ∀ {Λ : Type}
    (_analytic : ∀ k i, adm k i →
      Differentiable ℂ (G i) ∧ ∃ c d, harmonicFullRay c d (G i) ∧
        ∀ w, harmonicNewRoots w (L w) (D w) (x w i) (c w) (d w))
    (cusp : Λ → Prop) (central : Λ → ℝ → ℂ) (cond : Λ → ℝ)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ) (A : ℝ) (_ha : 0 ≤ A)
    (_series : ∀ Q u, u ∈ family Q → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (_tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        A * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (_criterion : ∀ B u, u ∈ family B ↔ cusp u ∧
      (∀ t : ℝ, 0 < t → central u t = 1) ∧ cond u ≤ B)
    (pol : ℕ → ι → P → ℂ → ℂ) (other : ℕ → ι → ℂ → ℂ)
    (places : ℕ → ι → Finset P) (cost : ℕ → ι → P → ℝ)
    (lifts : ℕ → ι → Λ)
    (_witness : ∀ᶠ j in atTop, let lift := lifts j
    (∃ (ω : ι → Xχ) (agree : ι → ι → P → Prop)
      (induces : ∀ a, (mellinClass (K₀ a) →* ℂˣ) → ι → Prop)
      (arch : ∀ a, (InfinitePlace F → Bool) → InfiniteAdeleRing (K₀ a) → ℂˣ),
      (∀ i ∈ ρ j, ∀ h ∈ ρ j, ω i = ω h) ∧
      (∀ i ∈ ρ j, ∀ h ∈ ρ j, cusp (lift i) → cusp (lift h) → lift i = lift h →
        ∀ᶠ w in cofinite, agree i h w) ∧
      (∀ i ∈ ρ j, ∀ h ∈ ρ j, cusp (lift i) → cusp (lift h) → (∀ᶠ w in cofinite, agree i h w) →
        ∃ ψ, harmonicContinuousWitness Y₀ x ω ψ i h) ∧
      (∀ a θ i h, i ∈ ρ j → h ∈ ρ j → ¬ cusp (lift i) → ¬ cusp (lift h) →
        induces a θ i → induces a θ h → i = h) ∧
    (∀ i ∈ ρ j, ¬ cusp (lift i) → ∃ a : Xχ, a ≠ 1 ∧ harmonicContinuousWitness Y₀ x ω a i i ∧
      ∃ (sign : InfinitePlace F → Bool) (θ : mellinClass (K₀ a) →* ℂˣ)
        (ν : ∀ w : FinitePlace (K₀ a), (fieldAt w)ˣ →* ℂˣ),
      induces a θ i ∧
      (∀ y : (AdeleRing (𝓞 (K₀ a)) (K₀ a))ˣ,
        θ (y : mellinClass (K₀ a)) = arch a sign y.val.1 * ∏ᶠ w, ν w (mellinFiniteUnit w y)) ∧
      (∀ w, ∀ᶠ z in 𝓝 (1 : (fieldAt w)ˣ), ν w z = 1) ∧
      ∀ w, harmonicInducingFormula (harmonicBelow F (K₀ a) w) w (ν w)
        ((D (harmonicBelow F (K₀ a) w)).label (x (harmonicBelow F (K₀ a) w) i)).1)))
    (_parameters : ∀ᶠ k in atTop, ∀ i ∈ ρ k,
      E ⊆ places k i ∧
      (∀ w ∈ places k i, harmonicPairedParameter w (cost k i w)
        (if w ∈ E then (c w : ℝ) else 0) (pol k i w) (pol k (tw i) w) (w ∈ E)) ∧
      (¬ cusp (lifts k i) → Differentiable ℂ (other k i) ∧
        adjointDetRay E (α₀ k i) (harmonicScalarExtension (pol k i)) (other k i)))
    (_image : ∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw, Differentiable ℂ (other k i) ∧
      adjointDetRay E (α₀ k i) (harmonicScalarExtension (pol k i)) (other k i))
    (_lifts : ∀ᶠ j in atTop, ∀ i ∈ ρ j, let u := lifts j i
      cusp u → (∀ y : ℝ, 0 < y → central u y = 1) ∧
        adjointDetRay E (α₀ j i) (harmonicScalarExtension (pol j i)) (full u) ∧
        ∃ (param : InfinitePlace F → Fin 3 → ℝ) (ε : ℂ) (bound b : ℝ),
        let k := k₀ j
        let N := ((Int.natAbs (NumberField.discr F):ℝ)^3) * adjointFiniteCost (places j i) (cost j i)
        (∀ v, param v = ![1,(k v:ℝ)-1,(k v:ℝ)]) ∧
        cond u = N * (∏ v, ∏ j, (3 + |param v j|)) ∧ ‖ε‖ = 1 ∧ 0 ≤ b ∧
        (∀ z : ℂ, -1 < z.re → z.re < 2 → ‖full u z‖ ≤ bound * Real.exp (b * ‖z‖^2)) ∧
        ∀ z : ℂ, z.re = -1 → z ≠ -1 →
          (N:ℂ)^(z/2) * adjointGammaFactor k z * full u z =
            ε * ((N:ℂ)^((1-z)/2) * adjointGammaFactor k (1-z) * full u (1-z)))
    (Z : ℂ → ℂ) (mz : MeromorphicAt Z 1) (_pole : mz.order = ((-1:ℤ) : WithTop ℤ))
    (_zeta : ∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
      Z z = ttDeletedZeta (F:=F) ∅ z * Complex.Gammaℝ z ^ Fintype.card (InfinitePlace F))
    (R : ℕ → ι → ℂ → ℂ)
    (_rows : ∀ᶠ k in atTop, ∀ i ∈ ρ k,
      (∃ mr : MeromorphicAt (R k i) 1, mr.order = ((-1:ℤ) : WithTop ℤ)) ∧
      (∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
        R k i z = harmonicTensorRankin E (n₀ k) (α₀ k i) (pol k i) z)),
    (∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      harmonicExplicitMV E η ξ s H α₀ η₁ Q m μ k i (pol k i) (other k i) Z) →
    let Z := fun (_ : ℕ) i => G (tw i) (1/2)
    (∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ᶠ n in atTop, positive n →
      lo * K n ≤ ((ρ n).card : ℝ) ∧ ((ρ n).card : ℝ) ≤ hi * K n) ∧
    (∀ h₀ : ℝ → ℝ, Tendsto h₀ atTop atTop →
      harmonicEligibleDensity positive (1/4) ρ (harmonicFullEvent K (h₀ ∘ K) ρ Z)) ∧
    ∀ ε : ℝ, 0 < ε → harmonicLogDensity positive (1/4) ρ Z K ε := by
  intro c K phase positive
  obtain ⟨ρ,tw,f₀,U,original,ht,iu,cont,mem,mul,diag,hw,classes,selected,negative,est⟩ :=
    harmonic_twisted_norm E η Y₀ x H D Q hh₀ hK t r hr χ hs fc V inter sep exh fell irr bls
      N hN support γ e d compat ν ρ₀ μ₀ mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ η₁ m μ hm₁ hμ spec ram
      prod principal ind bern dim model
  refine ⟨ρ,tw,f₀,U,original,ht,iu,cont,mem,mul,diag,hw,classes,selected,negative,?_⟩
  intro mult G K₀ fld nf alg
  obtain ⟨T,modulus,supp,placesEq,depth,build⟩ :=
    harmonic_fixed_ray E η Y₀ x H D Q K₀ t r hr χ hs fc V inter sep exh fell irr bls
      N hN support γ e d ρ original mult
  obtain ⟨X,one,finish⟩ := est G K₀ T modulus supp
  refine ⟨T,modulus,supp,placesEq,depth,X,one,?_⟩
  intro Λ analytic cusp central cond family full A ha series tz criterion pol other places cost
    lifts witness parameters image regular Z mz pole zeta R rows globalLaw
  let f := fun k i => if i ∈ ρ k ∧ cusp (lifts k i) then full (lifts k i) else other k i
  have onImage : ∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw, f k i = other k i := by
    filter_upwards [parameters,image,regular] with k hp hi hc
    intro i h
    unfold f
    split
    · next hgood =>
        obtain ⟨hsu,wd,_⟩ := hp i hgood.1
        obtain ⟨cen,ray,_⟩ := hc i hgood.1 hgood.2
        have model' := (harmonic_shared_adjoint E (places k i) hsu (cost k i)
          (fun w => (c w : ℝ)) (pol k i)
          (fun w hw => (harmonic_paired_parameter w _ _ _ _ _ (wd w hw)).1)).1
        have df := (series (cond (lifts k i)) (lifts k i)
          ((criterion _ _).mpr ⟨hgood.2,cen,le_rfl⟩)).1
        exact (harmonic_fixed_ray_eq E (α₀ k i) (pol k i) model' _ _ (hi i h).1 df
          (harmonic_tracefree_ray E _ _ _ (hi i h).2) ray).symm
    · rfl
  refine finish (Λ:=Λ) analytic (fun w => (c w : ℝ)) cusp central cond family full A ha
    series tz criterion pol f places cost ?_ ?_ Z mz pole zeta R rows ?_
  · filter_upwards [parameters,image,regular,onImage] with k hp hi hc he
    intro i h
    obtain ⟨sub,wd,exc⟩ := hp i h
    have mem' := mem_image_of_mem tw h
    rw [he _ mem']
    refine ⟨sub,wd,?_,(hi _ mem').2,(hi _ mem').1⟩
    by_cases hu : cusp (lifts k i)
    · rw [show f k i = full (lifts k i) from if_pos ⟨h,hu⟩]
      exact (hc i h hu).2.1
    rw [show f k i = other k i from if_neg (fun g => hu g.2)]
    exact (exc hu).2
  · filter_upwards [witness,parameters,regular] with k hw hp hc
    obtain ⟨ray,good,_⟩ := build X Λ cusp k (lifts k) hw
    refine ⟨_,lifts k,ray,?_,?_⟩
    · intro i h hb
      have hn := (mem_filter.mp hb).2
      rw [show f k i = other k i from if_neg (fun g => hn g.2)]
      exact ((hp i h).2.2 hn).1
    intro i hi
    obtain ⟨h,hu⟩ := (good i).mp hi
    obtain ⟨cen,_,rest⟩ := hc i h hu
    exact ⟨hu,cen,if_pos ⟨h,hu⟩,rest⟩
  filter_upwards [globalLaw,onImage] with k hg he
  intro i hi
  rw [he i hi]
  exact harmonic_explicit_mv E η ξ s H α₀ η₁ Q m μ k i (pol k i) (other k i) Z
    (hh₀ k) mz pole zeta (hg i hi)

end QuadraticTwists.Hilbert.Hecke
