import HilbertHarmonicMainSpectrum
import HilbertHarmonicAmbientRamification
import HilbertHarmonicFixedDimension
import HilbertHarmonicAmbientLevel
import HilbertHarmonicTensorHol

/-! §22, v1 lines 5057–5071. Individual bounds on holomorphic cusp forms
at nonzero ideal levels give both the required tensor representatives and,
with finite quotient volume, the dimensions for the same packet. -/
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
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 500000

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar projMeas projBorel


attribute [local instance] localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace F
local notation "m₀" => finitePGLHaar F

variable (E : Finset (FinitePlace F)) (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (Y₀ : ∀ w : FinitePlace F, HarmonicKirillovData w)
local notation "L" => (fun w => harmonicKirillovPlace w (Y₀ w))
variable (x : ∀ w, ι → (harmonicKirillovPlace w (Y₀ w)).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (D : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y₀ w)))
local notation "H₀" => Lp ℂ 2 (traceVolume m₀ η)
variable (Z₀ : ι → Type) [∀ i, NormedAddCommGroup (Z₀ i)]
  [∀ i, InnerProductSpace ℂ (Z₀ i)] [∀ i, CompleteSpace (Z₀ i)] [∀ i, Nontrivial (Z₀ i)]
  (π : ∀ i, TraceGroup F → Z₀ i ≃ₗᵢ[ℂ] Z₀ i)
  (e₀ : ∀ i, Z₀ i →ₗᵢ[ℂ] Lp ℂ 2 (traceVolume (finitePGLHaar F) η))
  (A₀ : ℕ → InfinitePlace F → RealPGL → ℓ²(Bool × ℕ, ℂ) ≃ₗᵢ[ℂ] ℓ²(Bool × ℕ, ℂ))
set_option quotPrecheck false
local notation "Q₀" => (fun i => LinearMap.range (e₀ i).toLinearMap)
local notation "X₀" => (fun i w => (L w).D.X (x w i))
local notation "d₀" => (fun i w => (L w).D.ρ (x w i))
local notation "u₀" => (fun i w => harmonicGoodUnit w (Y₀ w) (D w) (x w i))
local notation "X₁" => ℓ²(Bool × ℕ, ℂ)
local notation "V₀" => InfinitePlace F
local notation "adm" => (fun k i => harmonicArchAdmission η (Q₀ i) (H k))
local notation "n₀" => (fun k j => 2*H k j-1)
local notation "α₀" => (fun (_ : ℕ) i w => harmonicClassAlpha w (L w) (D w) (x w i))
local notation "a₁" => (fun i w => harmonicClassFirst w (L w) (D w) (x w i))
local notation "a₂" => (fun i w => harmonicClassSecond w (L w) (D w) (x w i))
local notation "Y" => AdeleRing (𝓞 F) F

local notation "q₀" => (fun w : FinitePlace F => Ideal.absNorm w.maximalIdeal.asIdeal)
local notation "Δ" => (NumberField.discr F : ℝ)
local notation "k₀" => (fun k j => 2 * H k j)

local notation "Xχ" => (mellinClass F →* ℂˣ)

local notation "μ₁" => (fun (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) (w : FinitePlace F) =>
  differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w • ν w)
local notation "inc" => (fun (G : ι → ℂ → ℂ) T (_ : ℕ) i => harmonicIncomplete T (a₁ i) (a₂ i) (G i))

local notation "I₂" => Set.Icc (-2:ℝ) 2
set_option maxRecDepth 5000

open QuadraticTwists.Arithmetic.Transfer QuadraticTwists.Typical

local notation "Γ₀" => MonoidHom.range (diagonalPGL F)
local notation "Ω₀" => traceVolume m₀ η
local notation "v₀" => harmonicMonomials (false,0)

/-- Realize a given level vector with an individual bound, before using finite dimension. -/
theorem harmonic_level_bounded_rep (n : V₀ → ℕ) (j : V₀) (hj : 1 < n j + 1)
    (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    {S : Set (AdeleRing (𝓞 F) F)} (hs : IsAddFundamentalDomain F S ξ)
    (vol : (ξ.restrict S).real Set.univ = 1)
    (M : Ideal (𝓞 F)) (hM : M ≠ 0)
    (bound : ∀ φ : TraceQuotient F → ℂ, Continuous φ → MemLp φ 2 Ω₀ → harmonicArchPoint n φ →
      (∀ a ∈ KLLevelSet M, ∀ y, φ (quotientRight Γ₀ (a,1) y) = φ y) →
      (∀ g, ttConstantTerm ξ φ S g = 0) → ∃ C : ℝ, ∀ y, ‖φ y‖ ≤ C)
    (z : H₀) (hz : z ∈ KLFixed η (harmonicArchSpace η n) M) :
    ∃ φ : TraceQuotient F → ℂ, Continuous φ ∧ ⇑z =ᵐ[Ω₀] φ ∧ ∃ C : ℝ, ∀ y, ‖φ y‖ ≤ C := by
  let u : harmonicFiniteSmooth η n := ⟨z,harmonic_level_incl η n M hM hz⟩
  let φ := harmonicRealization η n u
  have ae : ⇑z =ᵐ[Ω₀] φ := harmonic_realization_ae η n u
  exact ⟨φ,φ.continuous,ae,bound φ φ.continuous (MemLp.ae_eq ae (Lp.memLp z))
    (harmonic_realization_point η n u) ((harmonic_realization_level η n M u).mp hz)
    (harmonic_realization_cusp ξ hs vol η n j hj u)⟩

theorem harmonic_main_bounded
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
    (external : ∀ w ∈ E, harmonicEpsilonPair w (L w) (D w) χ (localExponent N w)
      (γ w) (e w) (d w))
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure]
    (v : InfinitePlace F)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
    (η₁ : Measure (TraceGroup F)) [η₁.IsHaarMeasure] :
    let ν₀ := fun w => harmonicShellReference w (ν w)
    (∀ w, (ν₀ w).IsHaarMeasure) ∧ (∀ w, ν₀ w (Units.val ⁻¹' unitShell w) = 1) ∧
    ∃ (ξ : Measure (AdeleRing (𝓞 F) F)) (s : Set (AdeleRing (𝓞 F) F)),
    ξ.IsAddHaarMeasure ∧ ξ.Regular ∧ IsAddFundamentalDomain F s ξ ∧
    ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹ ∧
    ∀ (J : lp Z₀ 2 ≃ₗᵢ[ℂ] (harmonicCuspSpace m₀ η ξ s))
    (_action : ∀ i g (z : Z₀ i),
      traceRight m₀ η g (J (lp.single 2 i z)) = J (lp.single 2 i (π i g z)))
    (_coord : ∀ i (z : Z₀ i), (J (lp.single 2 i z) : H₀) = e₀ i z)
    (_irred : ∀ i (W : Submodule ℂ (Z₀ i)), W ≠ ⊥ → IsClosed (W : Set (Z₀ i)) →
      (∀ g, ∀ z ∈ W, π i g z ∈ W) → W = ⊤)
    (_schur : ∀ i j (T : Z₀ i →L[ℂ] Z₀ j), T ≠ 0 →
      (∀ g z, T (π i g z) = π j g (T z)) →
      ∃ f : Z₀ i ≃ₗᵢ[ℂ] Z₀ j, ∀ g z, f (π i g z) = π j g (f z))
    (_separate : ∀ i j (f : Z₀ i ≃ₗᵢ[ℂ] Z₀ j), (∀ g z, f (π i g z) = π j g (f z)) → i = j)
    (_haar : ∀ j, η j = degreeHaar)
    (_act : ∀ k j, HarmonicMonomialAction (n₀ k j) (A₀ k j))
    (_smooth : ∀ k j, harmonicAmbientSmooth (A₀ k j))
    (_tensors :
      ∀ k i, adm k i →
      ∃ τ : (∀ w, X₀ i w) → (V₀ → X₁) → Z₀ i,
        (∀ (z y : ∀ w, X₀ i w) (c d : V₀ → X₁), (∀ᶠ w in cofinite, z w = u₀ i w) →
          (∀ᶠ w in cofinite, y w = u₀ i w) →
          ⟪τ z c,τ y d⟫_ℂ = (∏ᶠ w, ⟪z w,y w⟫_ℂ) * ∏ j, ⟪c j,d j⟫_ℂ) ∧
        (∀ (z : ∀ w, X₀ i w) (c : V₀ → X₁) (g : TraceGroup F), (∀ᶠ w in cofinite, z w = u₀ i w) →
          π i g (τ z c) = τ (fun w => d₀ i w (g.1 w) (z w)) (fun j => A₀ k j (g.2 j) (c j))))
    (_principal : ∀ w ∉ E, ∀ β : ℂˣ,
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) →
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ)⁻¹ →
      ∀ W : Submodule ℂ (LocalPGL (fieldAt w) → ℂ), W ≠ ⊥ →
      (∀ f ∈ W, harmonicSmoothInduced w β f) →
      (∀ g : LocalPGL (fieldAt w), ∀ f ∈ W, (fun x => f (x*g)) ∈ W) →
      ∀ f, harmonicSmoothInduced w β f → f ∈ W)
    (_ind : ∀ w ∉ E, harmonicUnitaryInductionCriterion w (harmonicKirillovPlace w (Y₀ w)))
    (_bern : ∀ w : P, harmonicBernsteinBound w)

    (_finite : IsFiniteMeasure Ω₀)
    (_bound : ∀ k, ∀ M : Ideal (𝓞 F), M ≠ 0 → ∀ φ : TraceQuotient F → ℂ,
      Continuous φ → MemLp φ 2 Ω₀ → harmonicArchPoint (n₀ k) φ →
      (∀ a ∈ KLLevelSet M, ∀ y, φ (quotientRight Γ₀ (a,1) y) = φ y) →
      (∀ g, ttConstantTerm ξ φ s g = 0) → ∃ C : ℝ, ∀ y, ‖φ y‖ ≤ C),
    let c := localExponent N
    let K := fun n => ∏ j, 2*(H n j:ℝ)
    let phase := fun k => (∏ j, (-1:ℝ)^(H k j)) * (∏ w ∈ E, labelSign (γ w))
    let positive := fun k => phase k = 1
    ∃ (ρ : ℕ → Finset ι) (tw : ι → ι) (f₀ : TraceQuotient F → ℂ)
      (U : Lp ℂ 2 (traceVolume m₀ η) ≃ₗᵢ[ℂ] Lp ℂ 2 (traceVolume m₀ η)),
      (∀ k i, i ∈ ρ k ↔ harmonicOriginal E c γ e d adm
        (fun w i => (D w).label (x w i)) (fun w i => (D w).label (t w (x w i))) k i) ∧
      Function.Involutive tw ∧ Function.Involutive U ∧ Continuous f₀ ∧
      (∀ i z, U z ∈ Q₀ (tw i) ↔ z ∈ Q₀ i) ∧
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
      ∀ (G : ι → ℂ → ℂ),
      (∀ k, ∀ i ∈ ρ k, harmonicStandardFE Δ q₀ (k₀ k)
        (fun w => (D w).label (x w (tw i))) (G (tw i))) →
      ((∀ k, phase k = -1 → ∀ i ∈ ρ k, G (tw i) (1/2) = 0) ∧
      ∀ (_mult : ∀ k, ∀ i ∈ ρ k, ∀ j ∈ ρ k, (∀ w, x w i = x w j) → i = j),
      ∀ (K₀ : Xχ → Type) [∀ e, Field (K₀ e)] [∀ e, NumberField (K₀ e)]
        [∀ a, Algebra F (K₀ a)],
      ∃ (T : ∀ a, Finset (FinitePlace (K₀ a))) (modulus : ∀ a, FinitePlace (K₀ a) → ℕ),
      (∀ a, ∀ u ∉ T a, modulus a u = 0) ∧
      (∀ a u, u ∈ T a ↔ ∃ v ∈ E,
        u.maximalIdeal.asIdeal ∣ v.maximalIdeal.asIdeal.map (algebraMap (𝓞 F) (𝓞 (K₀ a)))) ∧
      (∀ a u, modulus a u = 2 * localExponent N (harmonicBelow F (K₀ a) u)) ∧

      ∃ (X : Finset Xχ) (B : ℕ), 1 ∈ X ∧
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
    (β : Λ → P × Fin 3 → ℂ)
    (ω : ℕ → ι → Xχ)
    (_same : ∀ᶠ j in atTop, ∀ i ∈ ρ j, ∀ h ∈ ρ j, ω j i = ω j h)
    (_satake : ∀ᶠ j in atTop, ∀ i ∈ ρ j, cusp (lifts j i) → ∀ w ∉ E,
      (Matrix.diagonal (fun l => β (lifts j i) (w,l))).charpoly =
        (Matrix.diagonal (harmonicSatakeThree (α₀ j i w))).charpoly)
    (_ramakrishnan : ∀ᶠ j in atTop, ∀ i ∈ ρ j, ∀ h ∈ ρ j, cusp (lifts j i) → cusp (lifts j h) →
      (∀ᶠ w in cofinite, (harmonicEigen w (L w) (D w) (x w i))^2 =
        (harmonicEigen w (L w) (D w) (x w h))^2) →
      ∃ ψ, harmonicContinuousWitness Y₀ x (ω j) ψ i h)
    (_inductionData : ∀ᶠ j in atTop, let lift := lifts j
      ∃ (induces : ∀ a, (mellinClass (K₀ a) →* ℂˣ) → ι → Prop)
        (arch : ∀ a, (InfinitePlace F → Bool) → InfiniteAdeleRing (K₀ a) → ℂˣ),
      (∀ a θ i h, i ∈ ρ j → h ∈ ρ j → ¬ cusp (lift i) → ¬ cusp (lift h) →
        induces a θ i → induces a θ h → i = h) ∧
    (∀ i ∈ ρ j, ¬ cusp (lift i) → ∃ a : Xχ, a ≠ 1 ∧ harmonicContinuousWitness Y₀ x (ω j) a i i ∧
      ∃ (sign : InfinitePlace F → Bool) (θ : mellinClass (K₀ a) →* ℂˣ)
        (ν : ∀ w : FinitePlace (K₀ a), (fieldAt w)ˣ →* ℂˣ),
      induces a θ i ∧
      (∀ y : (AdeleRing (𝓞 (K₀ a)) (K₀ a))ˣ,
        θ (y : mellinClass (K₀ a)) = arch a sign y.val.1 * ∏ᶠ w, ν w (mellinFiniteUnit w y)) ∧
      (∀ w, ∀ᶠ z in 𝓝 (1 : (fieldAt w)ˣ), ν w z = 1) ∧
      ∀ w, harmonicInducingFormula (harmonicBelow F (K₀ a) w) w (ν w)
        ((D (harmonicBelow F (K₀ a) w)).label (x (harmonicBelow F (K₀ a) w) i)).1))
    (_bad : ∀ᶠ j in atTop, ∀ i ∈ ρ j, cusp (lifts j i) → ∀ w ∈ E, ∀ z : ℂ,
      pol j i w z = Polynomial.eval z (Matrix.diagonal (fun l => β (lifts j i) (w,l))).charpoly.reverse)
    (_euler : ∀ u, cusp u → adjointFullRay (β u) (full u))
    (_parameters : ∀ᶠ k in atTop, ∀ i ∈ ρ k,
      E ⊆ places k i ∧
      (∀ w ∈ places k i, harmonicReciprocalWD χ hs w (cost k i w)
        (if w ∈ E then (c w : ℝ) else 0) (pol k i w) (pol k (tw i) w) (w ∈ E) (tw i ∈ ρ k)) ∧
      (¬ cusp (lifts k i) → Differentiable ℂ (other k i) ∧
        ∃ β' : P × Fin 3 → ℂ, adjointFullRay β' (other k i) ∧
          (∀ w ∉ E, (Matrix.diagonal (fun l => β' (w,l))).charpoly =
            (Matrix.diagonal (harmonicSatakeThree (α₀ k i w))).charpoly) ∧
          ∀ w ∈ E, ∀ z : ℂ, pol k i w z =
            Polynomial.eval z (Matrix.diagonal (fun l => β' (w,l))).charpoly.reverse))
    (_lifts : ∀ᶠ j in atTop, ∀ i ∈ ρ j, let u := lifts j i
      cusp u → (∀ y : ℝ, 0 < y → central u y = 1) ∧
        ∃ (param : InfinitePlace F → Fin 3 → ℝ) (ε : ℂ) (bound b : ℝ),
        let k := k₀ j
        let N := ((Int.natAbs (NumberField.discr F):ℝ)^3) * adjointFiniteCost (places j i) (cost j i)
        (∀ v, param v = ![1,(k v:ℝ)-1,(k v:ℝ)]) ∧
        cond u = N * (∏ v, ∏ j, (3 + |param v j|)) ∧ ‖ε‖ = 1 ∧ 0 ≤ b ∧
        (∀ z : ℂ, -1 < z.re → z.re < 2 → ‖full u z‖ ≤ bound * Real.exp (b * ‖z‖^2)) ∧
        ∀ z : ℂ, z.re = -1 → z ≠ -1 →
          (N:ℂ)^(z/2) * adjointGammaFactor k z * full u z =
            ε * ((N:ℂ)^((1-z)/2) * adjointGammaFactor k (1-z) * full u (1-z)))
    (R : ℕ → ι → ℂ → ℂ)
    (_rankin : ∀ᶠ k in atTop, ∀ i ∈ ρ k,
      (∃ mr : MeromorphicAt (R k (tw i)) 1, mr.order = ((-1:ℤ) : WithTop ℤ)) ∧
      (∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
        R k (tw i) z = adjointCompleteZeta F z *
          (adjointGammaFactor (fun v => 2*H k v) z *
            (if cusp (lifts k i) then full (lifts k i) else other k i) z))),
    (∀ᶠ k in atTop, ∀ i ∈ ρ k,
      let g := if cusp (lifts k i) then full (lifts k i) else other k i
      harmonicGenuineLaw E η ξ s H α₀ η₁ Q₀ k (tw i) (pol k i) ν₀
        (g 1 * adjointGammaFactor (fun v => 2*H k v) 1)) →
    (∀ᶠ k in atTop, ∀ i ∈ ρ k,
      let g := if cusp (lifts k i) then full (lifts k i) else other k i
      harmonicRankinQuotient (R k (tw i)) (harmonicCompletedGerm F) 1 =
        g 1 * adjointGammaFactor (fun v => 2*H k v) 1 ∧ g 1 ≠ 0) ∧
    (∀ᶠ j in atTop, adjointImageLift (Χ:=Xχ) E 6 (5 * Module.finrank ℚ F) B X.card 0
      family full (K j) (ρ j) tw (α₀ j)) ∧
    (∀ n : ℕ, ∀ᶠ j in atTop, positive j → ∀ U : Finset Λ, U.card ≤ n →
      ∃ i ∈ ρ j, G (tw i) (1/2) ≠ 0 ∧ cusp (lifts j i) ∧ lifts j i ∉ U) ∧
    let c₁ := adjointFieldConstant
      (adjointMVConstant (Measure.prod (finitePGLHaar F) (Measure.pi η)) η₁
        (adjointCompleteTwo F) (idealClassResidue F)) (fun _ : InfinitePlace F => Real.pi)
    let b := ∏ v ∈ E, (L v).pl.real {x | (harmonicJointRule E c γ e d) v (twistPair (D v).label (t v) x)}
    let scal := fun n => c₁ / (∏ u, ((↑(2*H n u:ℕ):ℝ)-1))
    0 < c₁ ∧ 0 < b ∧ Tendsto (fun n => scal n * (ρ n).card) atTop (𝓝 b) ∧
    (∀ᶠ n in atTop, (ρ n).Nonempty ∧
      b / 2 * (1 / 2 : ℝ) ^ Module.finrank ℚ F / c₁ * K n ≤ (ρ n).card ∧
        ((ρ n).card:ℝ) ≤ 2*b / c₁ * K n) ∧
    let Z := fun (_ : ℕ) i => G (tw i) (1/2)
    (∀ h₀ : ℝ → ℝ, Tendsto h₀ atTop atTop →
      harmonicEligibleDensity positive (1/4) ρ (harmonicFullEvent K (h₀ ∘ K) ρ Z)) ∧
    (∀ ε : ℝ, 0 < ε → harmonicLogDensity positive (1/4) ρ Z K ε) ∧
    (∀ q : ℝ, q < 1/4 → ∀ᶠ k in atTop, positive k →
      0 < (ρ k).card ∧ q * ((ρ k).card : ℝ) <
        (((ρ k).filter fun i => G (tw i) (1/2) ≠ 0).card : ℝ)) ∧
    ∀ h₀ : ℝ → ℝ, Tendsto h₀ atTop atTop →
    ∀ (T : Finset P), Disjoint E T →
    let yρ := fun (_ : ℕ) i (v : T) => Set.projIcc (-2:ℝ) 2 (by norm_num)
      (harmonicEigen v.val (L v.val) (D v.val) (x v.val i))
    let νT := Measure.pi fun v : T => harmonicModel (Ideal.absNorm v.val.maximalIdeal.asIdeal)
    (∀ n, ∀ i ∈ ρ n, ∀ v : T, (yρ n i v).val =
      harmonicEigen v.val (L v.val) (D v.val) (x v.val i)) ∧
    harmonicLocalConclusion positive ρ (harmonicFullEvent K (h₀ ∘ K) ρ Z) yρ νT) := by
  intro ν₀
  obtain ⟨hν,mass,ξ,s,hξ,reg,axis,box,build⟩ :=
    harmonic_main_spectrum E η Y₀ x H D Z₀ π e₀ A₀ hh₀ hK t r hr χ hs fc V inter sep exh fell
      irr bls N hN support γ e d external ν v cover η₁
  refine ⟨hν,mass,ξ,s,hξ,reg,axis,box,?_⟩
  intro J action coord irred schur separate haar act smooth tensors principal ind bern finite bound
  letI : ξ.IsAddHaarMeasure := hξ
  letI : ξ.Regular := reg
  have vol : (ξ.restrict s).real Set.univ = 1 := by
    simp [measureReal_def,trace_domain_mass_one ξ box axis]
  have component : ∀ i g (z : Z₀ i), traceRight m₀ η g (e₀ i z) = e₀ i (π i g z) := by
    intro i g z
    rw [← coord,action,coord]
  have ht : harmonicAmbientInput E η Y₀ x H D Q₀ Z₀ π e₀ A₀ := by
    intro k i ok
    obtain ⟨τ,pair,equiv⟩ := tensors k i ok
    refine ⟨τ,pair,equiv,?_⟩
    intro T _ off
    let M := wwLevelIdeal T (fun w : ↥T => max 2 ((D w.val).label (x w.val i)).1)
    obtain ⟨hM,fixed⟩ := harmonic_ambient_level η Y₀ x H D Z₀ π e₀ A₀
      k i (component i) (act k) τ equiv T off
    have hol := harmonic_tensor_hol η Y₀ x H D Z₀ π e₀ A₀
      component hh₀ haar act k i τ pair equiv T
    have hj : 1 < n₀ k v + 1 := by
      change 1 < 2 * H k v - 1 + 1
      have := hh₀ k v
      omega
    exact harmonic_level_bounded_rep η (n₀ k) v hj ξ axis vol M hM (bound k M hM) _
      ⟨hol,fun a ha => fixed a ha (fun _ => v₀)⟩
  have ram := harmonic_ambient_ramification E η Y₀ x H D Q₀ Z₀ π e₀ A₀ component act ht
  have dim := harmonic_fixed_dimension η H hh₀ ξ axis box finite bound
  exact build J action coord irred schur separate haar act smooth ht ram principal ind bern dim

end QuadraticTwists.Hilbert.Hecke
