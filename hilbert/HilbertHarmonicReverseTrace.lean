import HilbertHarmonicCanonicalTraceEighth
import HilbertHarmonicBlockSlice
import HilbertHarmonicFixedConductor
import HilbertHarmonicLevelEigen
import HilbertHarmonicProductDisk
import HilbertHarmonicReverseGoodAxis
import HilbertHarmonicReverseAtkinAxis
import HilbertHarmonicSliceMoment

/-! §30, 7036–7046. A single adelized level vector
supplies both prime calculations for a canonical classical newform,
assuming lower-level exclusion in its own spectral block. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
local notation "P" => FinitePlace ℚ
local notation "R₀" => InfinitePlace ℚ
local notation "F₀" => finitePGLHaar ℚ

open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density Asymptotics
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
variable {ι : Type}

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 500000

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar projMeas projBorel
attribute [local instance] localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
local notation "Forms" => ({z : ℂ // 0 < Complex.im z} → ℂ)
set_option maxRecDepth 6000

/-- The normalized Fourier expansion prevents the entire axis from vanishing.
The same vector therefore witnesses admission at half the classical weight. -/
theorem harmonic_reverse_axis_admission
    (η : InfinitePlace ℚ → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (N n : ℕ) (f : Forms) (b : ℕ → ℂ) (new : harmonicNormalizedCusp N (2*(n+2)) f b)
    (T : Submodule ℂ (Lp ℂ 2 (traceVolume F₀ η)))
    (z : harmonicFiniteSmooth η (fun _ => 2*(n+1)+1)) (mem : z.val ∈ T)
    (c : ℂ) (cn : c ≠ 0)
    (upper : ∀ u : {u : ℂ // 0 < Complex.im u},
      harmonicUpperAxis (n+1) (harmonicRealization η (fun _ => 2*(n+1)+1) z) u.val = c * f u) :
    z.val ≠ 0 ∧ harmonicArchAdmission η T (fun _ => n+2) := by
  have nz : z.val ≠ 0 := by
    intro hz
    have z0 : z = 0 := Subtype.ext hz
    have zero : ∀ u : {u : ℂ // 0 < Complex.im u}, HasSum (fun j : ℕ => (0:ℂ) *
        Complex.exp (2*Real.pi*Complex.I*((j:ℂ)+1)*u.val)) (f u) := by
      intro u
      have hu : c * f u = 0 := by
        rw [← upper u,z0,map_zero]
        exact mul_zero _
      have h0 := (mul_eq_zero.mp hu).resolve_left cn
      simp only [zero_mul,h0]
      exact hasSum_zero
    have bad := harmonic_packet_unique b (fun _ => 0) f new.2.2.1 zero 1 one_pos
    rw [new.2.1] at bad
    exact one_ne_zero bad
  refine ⟨nz,z.val,mem,?_,nz⟩
  change z.val ∈ harmonicArchSpace η (fun _ => 2*(n+2)-1)
  rw [show 2*(n+2)-1 = 2*(n+1)+1 by omega]
  exact z.property.1

/-- At a prime dividing a squarefree level, a spherical local label would
supply a nonzero unit-fixed vector at this very weight in the same block. -/
theorem harmonic_reverse_exact_level
    (η : InfinitePlace ℚ → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (N : ℕ) (hN : Squarefree N) (k : InfinitePlace ℚ → ℕ) (I : Ideal (𝓞 ℚ))
    (lev : ∀ w : P, localExponent I w = N.factorization (harmonicRatNorm w))
    (T : Submodule ℂ (Lp ℂ 2 (traceVolume F₀ η)))
    (red : harmonicReducing η T)
    (irr : ∀ Y, Y ≤ T → Y ≠ ⊥ → harmonicReducing η Y → Y = T)
    (z : KLFixed η (harmonicArchSpace η k) I) (mem : z.val ∈ T) (nz : z.val ≠ 0)
    (w : P) (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 ℚ)) w))
    (J : MixedFamily w L) (σ : L.D.Ω) (slice : harmonicHasSlice w L F₀ η T σ)
    (noLower : harmonicRatNorm w ∣ N →
      ¬ ∃ y ∈ ((KLFixed η (harmonicArchSpace η k) I ⊓ T) ⊓ harmonicUnitSpace w η), y ≠ 0) :
    (J.label σ).1 = localExponent I w := by
  have ub := (harmonic_slice_conductor w η I L J σ T (harmonicArchSpace η k) red irr slice
    ⟨z.val,mem,z.property,nz⟩).1
  rw [lev] at ub ⊢
  by_cases dv : harmonicRatNorm w ∣ N
  · rw [Nat.factorization_eq_one_of_squarefree hN (harmonic_rat_prime w) dv] at ub ⊢
    have pos : (J.label σ).1 ≠ 0 := by
      intro eq
      obtain ⟨y,hy,fy,ny,_⟩ := harmonic_slice_new_eigen w η L J σ T slice eq
      exact noLower dv (harmonic_level_spherical w η k I T red irr z.val z.property mem nz
        y hy ny fy)
    exact le_antisymm ub (Nat.one_le_iff_ne_zero.mpr pos)
  rw [Nat.factorization_eq_zero_of_not_dvd dv] at ub ⊢
  exact Nat.eq_zero_of_le_zero ub

variable (N : ℕ) (D : ℤ) (hN : Squarefree N) (hD : rationalFundamental D)
local notation "S" => patternPrimes N D
local notation "E" => harmonicRatSupport N D
local notation "l" => (fun v : P => N.factorization (harmonicRatNorm v))

local notation "B₀" => D.natAbs.primeFactors
local notation "W₀" => harmonicRatPlace
variable (Y₀ : ∀ w : P, HarmonicKirillovData w)
local notation "M" => (fun w => harmonicKirillovPlace w (Y₀ w))

local notation "Cχ" => mellinClass ℚ →* ℂˣ

include hN in
/-- Use one vector and one scale for every prime of each canonical form.
Both sign estimates retain their original analytic hypotheses. -/
theorem harmonic_reverse_trace {Λ : Type}
    (A : ∀ v, MixedFamily v (M v)) (t : ∀ v, (M v).D.Ω → (M v).D.Ω)
    (r : P → ℕ) (data : ∀ v, harmonicRelativeInput v (M v) (A v) (t v) (r v))
    (V : ∀ v i, (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X (t v i))
    (un : ∀ v (hd : ¬ (harmonicRatNorm v:ℤ) ∣ D) i m z,
      (M v).D.ρ (t v i) ((M v).H.e (projAt v m)) (V v i z) =
      harmonicRatUnram v (harmonic_rat_unit D hD v hd).unit m.val.det •
        V v i ((M v).D.ρ i ((M v).H.e (projAt v m)) z))
    (ram : ∀ p (hp : p ∈ B₀),
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      ∀ i m z, (M (W₀ p)).D.ρ (t (W₀ p) i) ((M (W₀ p)).H.e (projAt (W₀ p) m)) (V (W₀ p) i z) =
      harmonicPadicChar hD hp ((harmonic_completion (p:=p)).choose m.val.det) •
        V (W₀ p) i ((M (W₀ p)).D.ρ i ((M (W₀ p)).H.e (projAt (W₀ p) m)) z))

    (H : ℕ → InfinitePlace ℚ → ℕ)
    (x : ∀ v, ι → (M v).D.Ω)
    (H_eq : ∀ n j, H n j = n+2)
    (η : InfinitePlace ℚ → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (ν : ∀ w : FinitePlace ℚ, Measure (fieldAt w)ˣ) (ρ₀ : Measure ℝˣ)
    [∀ w, (ν w).IsHaarMeasure] [ρ₀.IsHaarMeasure]
    (μ₀ : Measure (AdeleRing (𝓞 ℚ) ℚ)ˣ) [μ₀.IsHaarMeasure]
    (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : μ₀ (mixedIdeleStd ℚ) = (∏ _v : InfinitePlace ℚ, ρ₀ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
    (hρ₀ : ρ₀ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (v : InfinitePlace ℚ)
    (u : Set (AdeleRing (𝓞 ℚ) ℚ)ˣ) (hu₀ : IsAddFundamentalDomain (Additive ℚˣ) u μ₀)

    (cover : ∀ w : FinitePlace ℚ, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 ℚ) → w ∈ E)
    (ξ : Measure (AdeleRing (𝓞 ℚ) ℚ)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 ℚ) ℚ)) (axis : IsAddFundamentalDomain ℚ s ξ)
    (ha₀ : ξ (stdBox ℚ) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 ℚ)):ℝ))⁻¹)
    (η₁ : Measure (TraceGroup ℚ)) [η₁.IsHaarMeasure]
    (m : InfinitePlace ℚ → Measure ℝˣ) [∀ j, (m j).IsHaarMeasure]
    (μ : ∀ w : FinitePlace ℚ, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
    (hm₁ : ∀ j, m j (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) =
      differentScale (localExponent (differentIdeal ℤ (𝓞 ℚ))) w)
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume F₀ η)))
    (spec : HarmonicSpectrum (traceRight F₀ η) (harmonicCuspSpace F₀ η ξ s) Q)
    (support : ∀ k i, harmonicArchAdmission η (Q i) (H k) →
      {w | ((A w).label (x w i)).1 ≠ 0}.Finite)
    (h₀ : ℝ → ℝ) (hh₀ : Tendsto h₀ atTop atTop)
    (ind : ∀ w, harmonicUnitaryInductionCriterion w (M w))
    (principal : ∀ (w : P) (β : ℂˣ),
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) →
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ)⁻¹ →
      ∀ Y : Submodule ℂ (LocalPGL (fieldAt w) → ℂ), Y ≠ ⊥ →
      (∀ f ∈ Y, harmonicSmoothInduced w β f) →
      (∀ g : LocalPGL (fieldAt w), ∀ f ∈ Y, (fun x => f (x*g)) ∈ Y) →
      ∀ f, harmonicSmoothInduced w β f → f ∈ Y)
    (model : ∀ n j, harmonicDiskModel (η j) (2*(n+1)+1))
    (bern : ∀ w : P, harmonicBernsteinBound w)
    (dim : ∀ k, ∀ J : Ideal (𝓞 ℚ), J ≠ 0 → FiniteDimensional ℂ
      (KLFixed η (harmonicArchSpace η (fun j => 2*H k j-1)) J))
    (products : ∀ T : Finset P, E ⊆ T → ∀ k i, harmonicArchAdmission η (Q i) (H k) →
      (∀ w ∉ T, ((A w).label (x w i)).1 = 0) → harmonicProductDisk T η Y₀ x H A Q k i)
    (G : ι → ℂ → ℂ)
    (input : ∀ n i, harmonicArchAdmission η (Q i) (H n) →
      Differentiable ℂ (G i) ∧ ∃ c d : P → ℂ, harmonicFullRay c d (G i) ∧
        ∀ w, harmonicNewRoots w (M w) (A w) (x w i) (c w) (d w)) :
    let U := harmonicCanonicalNew N hN
    let d := fun w : ↥E => N.factorization (harmonicRatNorm w.val)
    let I := wwLevelIdeal E d
    let k := fun n : ℕ => fun _ : InfinitePlace ℚ => 2*(n+1)+1
    let V₀ := fun n => KLFixed η (harmonicArchSpace η (k n)) I
    ∀ (_reverse : ∀ n f b, harmonicClassicalNew N n (U n) f b →
      ∃ i, ∃ z : harmonicFiniteSmooth η (k n),
        z.val ∈ V₀ n ∧ z.val ∈ Q i ∧
        (∃ c : ℂ, c ≠ 0 ∧ ∀ u : {u : ℂ // 0 < Complex.im u},
          harmonicUpperAxis (n+1) (harmonicRealization η (k n) z) u.val = c * f u) ∧
        ∀ w : P, harmonicRatNorm w ∣ N →
          ¬ ∃ y ∈ ((V₀ n ⊓ Q i) ⊓ harmonicUnitSpace w η), y ≠ 0)
    (_spherical : ∀ w, ∀ i j : (M w).D.Ω, ((A w).label i).1 = 0 → ((A w).label j).1 = 0 →
      let a := harmonicClassAlpha w (M w) (A w) i
      let b := harmonicClassAlpha w (M w) (A w) j
      (b = a ∨ b = a⁻¹) →
      ∃ V : (M w).D.X i ≃ₗᵢ[ℂ] (M w).D.X j,
        ∀ g z, (M w).D.ρ j g (V z) = V ((M w).D.ρ i g z))
    (_strong : ∀ n i j, harmonicArchAdmission η (Q i) (H n) →
      harmonicArchAdmission η (Q j) (H n) →
      (∀ᶠ w in cofinite, ((A w).label (x w i)).1 = 0 ∧
        ((A w).label (x w j)).1 = 0 ∧ x w i = x w j) → i = j),
    let h := fun n : ℕ => h₀ (2*((n:ℝ)+2))
    (∃ s₀ : ℕ → Finset ι,
      (∀ n i, i ∈ s₀ n ↔ harmonicArchAdmission η (Q i) (H n) ∧
        ∀ w, ((A w).label (x w i)).1 = l w) ∧

    ∃ tw : ι → ι, Function.Involutive tw ∧
      (∀ k i, harmonicArchAdmission η (Q i) (H k) → harmonicArchAdmission η (Q (tw i)) (H k)) ∧
      (∀ k i, harmonicArchAdmission η (Q i) (H k) → ∀ w, x w (tw i) = t w (x w i)) ∧
    ∃ χ : ℤˣ, (χ:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p) ∧
    let K := fun n : ℕ => 2*((n:ℝ)+2)
    let P₀ := fun (δ σ : ↥N.primeFactors → ℤˣ) => ∀ p, σ p = δ p
    let count := fun δ k => (harmonicSignedClassical N k (U k) (P₀ δ)).ncard
    let hit := fun δ k => (harmonicClassicalEvent N k D (h k) (U k) (P₀ δ)).ncard
    let phase := fun (δ : ↥N.primeFactors → ℤˣ) (k : ℕ) =>
      (-1:ℤ)^(k+2) * (Int.sign D * rationalKronecker D (∏ p ∈ S, p) *
        ((∏ p, harmonicResidualSigns N D δ p : ℤˣ):ℤ)) = 1
    (∀ δ k, ∀ f ∈ harmonicSignedClassical N k (U k) (P₀ δ), ∀ b,
      harmonicClassicalNew N k (U k) f b →
      ∃! J, harmonicClassicalTwistRay D b J ∧ (¬phase δ k → J ((k:ℂ)+2) = 0)) ∧
    (∀ δ k, ¬ phase δ k → ∀ f ∈ harmonicSignedClassical N k (U k) (P₀ δ),
      ∀ b J, harmonicClassicalNew N k (U k) f b → harmonicClassicalTwistRay D b J →
        J ((k:ℂ)+2) = 0) ∧

    let root := fun n : ℕ => patternRoot χ (n+1)
    let res := harmonicResidualSigns N D
    let total := fun n R => (harmonicSignedClassical N n (U n) (fun σ => R (res σ))).ncard
    let events := fun n R => (harmonicClassicalEvent N n D (h n) (U n) (fun σ => R (res σ))).ncard

    ∀
    (ω : ℕ → ι → Cχ) (_same : ∀ n, ∀ i ∈ s₀ n, ∀ k ∈ s₀ n, ω n i = ω n k)
    (_classify : ∀ χ : Cχ, Continuous χ → χ ≠ 1 → (∀ z, χ z ^ 2 = 1) →
      ∃ d : ℤ, ∃ hd : rationalFundamental d, d ≠ 1 ∧ χ = harmonicIdeleClass hd Rat.infinitePlace)
    (lift : ℕ → ι → Λ) (cusp : Λ → Prop)
    (_self : ∀ n, ∀ i ∈ s₀ n, ¬ cusp (lift n i) →
      ∃ χ : Cχ, Continuous χ ∧ χ ≠ 1 ∧ (∀ z, ω n i z = χ (z ^ 2) * ω n i z) ∧
        harmonicLiftWitness (fun w => harmonicKirillovPlace w (Y₀ w)) (fun v => x v i) (fun v => x v i) χ)
    (β : Λ → P × Fin 3 → ℂ)
    (_match : ∀ n, ∀ i ∈ s₀ n, cusp (lift n i) → ∀ w ∉ E,
      (Matrix.diagonal (fun j => β (lift n i) (w,j))).charpoly =
        (Matrix.diagonal (harmonicSatakeThree (harmonicClassAlpha w (M w) (A w) (x w i)))).charpoly)
    (_ramakrishnan : ∀ n, ∀ i ∈ s₀ n, ∀ k ∈ s₀ n, cusp (lift n i) → cusp (lift n k) →
      (∀ᶠ w in cofinite, (harmonicEigen w (M w) (A w) (x w i))^2 =
        (harmonicEigen w (M w) (A w) (x w k))^2) →
      ∃ χ : Cχ, Continuous χ ∧ (∀ z, ω n k z = χ (z ^ 2) * ω n i z) ∧
        harmonicLiftWitness (fun w => harmonicKirillovPlace w (Y₀ w)) (fun v => x v i) (fun v => x v k) χ)
    (central : Λ → ℝ → ℂ) (cond : Λ → ℝ) (full : Λ → ℂ → ℂ)
    (family : ℝ → Finset Λ)
    (_law : ∀ Q u, u ∈ family Q ↔ cusp u ∧ (∀ y : ℝ, 0 < y → central u y = 1) ∧ cond u ≤ Q)
    (_series : ∀ Q, ∀ u ∈ family Q, Differentiable ℂ (full u) ∧
      ∃ f : ℕ → ℂ, f 1 = 1 ∧ ∀ z : ℂ, 1 < z.re → LSeriesHasSum f z (full u z))
    (c : ℝ) (_hc : 0 ≤ c)
    (_euler : ∀ a, cusp a → adjointFullRay (β a) (full a))
    (_completed : ∀ᶠ k in atTop,
      ∀ i ∈ s₀ k, cusp (lift k i) →
        (∀ y : ℝ, 0 < y → central (lift k i) y = 1) ∧
        ∃ (Q : ℝ) (param : R₀ → Fin 3 → ℝ), let f := full (lift k i)
        harmonicConductorModels N D Q (harmonicScalarExtension (fun w z =>
          Polynomial.eval z (Matrix.diagonal (fun j => β (lift k i) (w,j))).charpoly.reverse)) ∧
        (∀ v, param v = ![1,((2 * H k v:ℕ):ℝ)-1,((2 * H k v:ℕ):ℝ)]) ∧
        cond (lift k i) = Q * (∏ v, ∏ j, (c + |param v j|)) ∧
        ∃ (ε : ℂ) (H₁ b : ℝ), ‖ε‖ = 1 ∧ 0 ≤ b ∧
        (∀ z : ℂ, -1 < z.re → z.re < 2 → ‖f z‖ ≤ H₁ * Real.exp (b * ‖z‖^2)) ∧
        ∀ z : ℂ, z.re = -1 → z ≠ -1 →
          (Q:ℂ)^(z/2) * adjointGammaFactor (fun v : R₀ => 2 * H k v) z * f z =
            ε * ((Q:ℂ)^((1-z)/2) * adjointGammaFactor (fun v : R₀ => 2 * H k v) (1-z) * f (1-z)))
    (C₂ : ℝ) (_pos : 0 ≤ C₂)
    (_tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        C₂ * (Q*T^(Module.finrank ℚ ℚ))^(adjointTZPower * (1-σ)))
    (R : ℕ → ι → ℂ → ℂ),
    let α := fun (_ : ℕ) i w => harmonicClassAlpha w (M w) (A w) (x w i)
    let pol := fun k i w z => Polynomial.eval z
      (Matrix.diagonal (fun j => β (lift k (tw i)) (w,j))).charpoly.reverse
    (∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image tw,
      (∃ mr : MeromorphicAt (R k i) 1, mr.order = ((-1:ℤ) : WithTop ℤ)) ∧
      (∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
        R k i z = harmonicTensorRankin E (fun j => 2*H k j-1) (α k i) (pol k i) z)) →
    (∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image tw,
      harmonicSingleMV E η ξ s H α η₁ Q k i (pol k i) (R k i)
        (fun w => harmonicShellReference w (μ w))) →
    (∀ δ, ∀ g : ℕ → ℕ, StrictMono g → (∀ᶠ j in atTop, phase δ (g j)) →
      (∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ᶠ j in atTop,
        lo * K (g j) ≤ (count δ (g j) : ℝ) ∧ (count δ (g j) : ℝ) ≤ hi * K (g j)) ∧
      (1/4 ≤ liminf (fun j => (hit δ (g j):ℝ) / count δ (g j)) atTop) ∧
      (∀ e : ℝ, 0 < e → 1/4 ≤ liminf (fun j =>
        ((harmonicPatternObserved N (g j) D (U (g j)) (P₀ δ)
          (fun z => Real.log (K (g j)) ^ (-1/2-e) < ‖z‖)).ncard:ℝ) / count δ (g j)) atTop) ∧
      1/4 ≤ liminf (fun j =>
        ((harmonicPatternObserved N (g j) D (U (g j)) (P₀ δ) (fun z => z ≠ 0)).ncard:ℝ) /
          count δ (g j)) atTop) ∧
    ((patternPrimes N D).Nonempty →
    (∀ s : ℤˣ, Tendsto (fun n => (total n (fun r => root n * ∏ p, r p = s) : ℝ) /
        total n (fun _ => True)) atTop (𝓝 (1/2))) ∧
    1/8 ≤ liminf (fun n => (events n (fun _ => True) : ℝ) / total n (fun _ => True)) atTop ∧
    (∀ e : ℝ, 0 < e → 1/8 ≤ liminf (fun n =>
      ((harmonicObserved N n D (U n) (fun z => Real.log (K n) ^ (-1/2-e) < ‖z‖)).ncard:ℝ) /
        total n (fun _ => True)) atTop) ∧
    1/8 ≤ liminf (fun n =>
      ((harmonicObserved N n D (U n) (fun z => z ≠ 0)).ncard:ℝ) /
        total n (fun _ => True)) atTop)) ∧
    ((N:ℤ) ∣ D →
    ∃ s₀ : ℕ → Finset ι,
      (∀ n i, i ∈ s₀ n ↔ harmonicArchAdmission η (Q i) (H n) ∧
        ∀ w, ((A w).label (x w i)).1 = l w) ∧

    ∃ tw : ι → ι, Function.Involutive tw ∧
      (∀ k i, harmonicArchAdmission η (Q i) (H k) → harmonicArchAdmission η (Q (tw i)) (H k)) ∧
      (∀ k i, harmonicArchAdmission η (Q i) (H k) → ∀ w, x w (tw i) = t w (x w i)) ∧
    ∃ χ : ℤˣ, (χ:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p) ∧
    let K := fun n : ℕ => 2*((n:ℝ)+2)
    let P₀ := fun (δ σ : ↥N.primeFactors → ℤˣ) => ∀ p, σ p = δ p
    let count := fun δ k => (harmonicSignedClassical N k (U k) (P₀ δ)).ncard
    let hit := fun δ k => (harmonicClassicalEvent N k D (h k) (U k) (P₀ δ)).ncard
    let phase := fun (δ : ↥N.primeFactors → ℤˣ) (k : ℕ) =>
      (-1:ℤ)^(k+2) * (Int.sign D * rationalKronecker D (∏ p ∈ S, p) *
        ((∏ p, harmonicResidualSigns N D δ p : ℤˣ):ℤ)) = 1
    (∀ δ k, ∀ f ∈ harmonicSignedClassical N k (U k) (P₀ δ), ∀ b,
      harmonicClassicalNew N k (U k) f b →
      ∃! J, harmonicClassicalTwistRay D b J ∧ (¬phase δ k → J ((k:ℂ)+2) = 0)) ∧
    (∀ δ k, ¬ phase δ k → ∀ f ∈ harmonicSignedClassical N k (U k) (P₀ δ),
      ∀ b J, harmonicClassicalNew N k (U k) f b → harmonicClassicalTwistRay D b J →
        J ((k:ℂ)+2) = 0) ∧

    let res := harmonicResidualSigns N D
    let total := fun n R => (harmonicSignedClassical N n (U n) (fun σ => R (res σ))).ncard
    let events := fun n R => (harmonicClassicalEvent N n D (h n) (U n) (fun σ => R (res σ))).ncard

    ∀
    (ω : ℕ → ι → Cχ) (_same : ∀ n, ∀ i ∈ s₀ n, ∀ k ∈ s₀ n, ω n i = ω n k)
    (_classify : ∀ χ : Cχ, Continuous χ → χ ≠ 1 → (∀ z, χ z ^ 2 = 1) →
      ∃ d : ℤ, ∃ hd : rationalFundamental d, d ≠ 1 ∧ χ = harmonicIdeleClass hd Rat.infinitePlace)
    (lift : ℕ → ι → Λ) (cusp : Λ → Prop)
    (_self : ∀ n, ∀ i ∈ s₀ n, ¬ cusp (lift n i) →
      ∃ χ : Cχ, Continuous χ ∧ χ ≠ 1 ∧ (∀ z, ω n i z = χ (z ^ 2) * ω n i z) ∧
        harmonicLiftWitness (fun w => harmonicKirillovPlace w (Y₀ w)) (fun v => x v i) (fun v => x v i) χ)
    (β : Λ → P × Fin 3 → ℂ)
    (_match : ∀ n, ∀ i ∈ s₀ n, cusp (lift n i) → ∀ w ∉ E,
      (Matrix.diagonal (fun j => β (lift n i) (w,j))).charpoly =
        (Matrix.diagonal (harmonicSatakeThree (harmonicClassAlpha w (M w) (A w) (x w i)))).charpoly)
    (_ramakrishnan : ∀ n, ∀ i ∈ s₀ n, ∀ k ∈ s₀ n, cusp (lift n i) → cusp (lift n k) →
      (∀ᶠ w in cofinite, (harmonicEigen w (M w) (A w) (x w i))^2 =
        (harmonicEigen w (M w) (A w) (x w k))^2) →
      ∃ χ : Cχ, Continuous χ ∧ (∀ z, ω n k z = χ (z ^ 2) * ω n i z) ∧
        harmonicLiftWitness (fun w => harmonicKirillovPlace w (Y₀ w)) (fun v => x v i) (fun v => x v k) χ)
    (central : Λ → ℝ → ℂ) (cond : Λ → ℝ) (full : Λ → ℂ → ℂ)
    (family : ℝ → Finset Λ)
    (_law : ∀ Q u, u ∈ family Q ↔ cusp u ∧ (∀ y : ℝ, 0 < y → central u y = 1) ∧ cond u ≤ Q)
    (_series : ∀ Q, ∀ u ∈ family Q, Differentiable ℂ (full u) ∧
      ∃ f : ℕ → ℂ, f 1 = 1 ∧ ∀ z : ℂ, 1 < z.re → LSeriesHasSum f z (full u z))
    (c : ℝ) (_hc : 0 ≤ c)
    (_euler : ∀ a, cusp a → adjointFullRay (β a) (full a))
    (_completed : ∀ᶠ k in atTop,
      ∀ i ∈ s₀ k, cusp (lift k i) →
        (∀ y : ℝ, 0 < y → central (lift k i) y = 1) ∧
        ∃ (Q : ℝ) (param : R₀ → Fin 3 → ℝ), let f := full (lift k i)
        harmonicConductorModels N D Q (harmonicScalarExtension (fun w z =>
          Polynomial.eval z (Matrix.diagonal (fun j => β (lift k i) (w,j))).charpoly.reverse)) ∧
        (∀ v, param v = ![1,((2 * H k v:ℕ):ℝ)-1,((2 * H k v:ℕ):ℝ)]) ∧
        cond (lift k i) = Q * (∏ v, ∏ j, (c + |param v j|)) ∧
        ∃ (ε : ℂ) (H₁ b : ℝ), ‖ε‖ = 1 ∧ 0 ≤ b ∧
        (∀ z : ℂ, -1 < z.re → z.re < 2 → ‖f z‖ ≤ H₁ * Real.exp (b * ‖z‖^2)) ∧
        ∀ z : ℂ, z.re = -1 → z ≠ -1 →
          (Q:ℂ)^(z/2) * adjointGammaFactor (fun v : R₀ => 2 * H k v) z * f z =
            ε * ((Q:ℂ)^((1-z)/2) * adjointGammaFactor (fun v : R₀ => 2 * H k v) (1-z) * f (1-z)))
    (C₂ : ℝ) (_pos : 0 ≤ C₂)
    (_tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        C₂ * (Q*T^(Module.finrank ℚ ℚ))^(adjointTZPower * (1-σ)))
    (R : ℕ → ι → ℂ → ℂ),
    let α := fun (_ : ℕ) i w => harmonicClassAlpha w (M w) (A w) (x w i)
    let pol := fun k i w z => Polynomial.eval z
      (Matrix.diagonal (fun j => β (lift k (tw i)) (w,j))).charpoly.reverse
    (∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image tw,
      (∃ mr : MeromorphicAt (R k i) 1, mr.order = ((-1:ℤ) : WithTop ℤ)) ∧
      (∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
        R k i z = harmonicTensorRankin E (fun j => 2*H k j-1) (α k i) (pol k i) z)) →
    (∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image tw,
      harmonicSingleMV E η ξ s H α η₁ Q k i (pol k i) (R k i)
        (fun w => harmonicShellReference w (μ w))) →
    (∀ k, ∀ i ∈ s₀ k, cusp (lift k i)) ∧
    ∀ g : ℕ → ℕ, StrictMono g → (∀ᶠ j in atTop, 0 < (-1:ℤ)^(g j+2)*D) →
      (∀ δ, ∀ᶠ j in atTop, phase δ (g j)) ∧
      (∀ q : ℝ, q < 1/4 → ∀ᶠ j in atTop, ∀ δ, q < (hit δ (g j):ℝ) / count δ (g j)) ∧
      (1/4 ≤ liminf (fun j => (events (g j) (fun _ => True):ℝ) /
        total (g j) (fun _ => True)) atTop) ∧
      ∀ δ, (∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ᶠ j in atTop,
        lo * K (g j) ≤ (count δ (g j) : ℝ) ∧ (count δ (g j) : ℝ) ≤ hi * K (g j)) ∧
        1/4 ≤ liminf (fun j => (hit δ (g j):ℝ) / count δ (g j)) atTop) := by
  intro U d I k V₀ reverse spherical strong
  have lev (w : P) : localExponent I w = N.factorization (harmonicRatNorm w) := by
    rw [show I = wwLevelIdeal E d from rfl,wwLevelIdeal_exponent]
    split
    · rfl
    next hw => exact (harmonic_rat_outside N D hN hD w hw).symm
  have tensor (T : Finset P) (ht : E ⊆ T) j i a b :=
    harmonic_product_disk T η Y₀ x H A Q j i (products T ht j i a b)
  have slices := (harmonic_block_slices E η Y₀ x H A Q support tensor).1
  refine harmonic_canonical_trace_eighth (Λ := Λ) N D hN hD Y₀ A t r data V un ram
    H x H_eq η ν ρ₀ μ₀ mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ η₁ m μ hm₁ hμ
    Q spec support h₀ hh₀ ind principal model bern dim products G input ?_ spherical strong
  intro n f b hf
  obtain ⟨i,z,fixed,mem,⟨c,cn,upper⟩,noLower⟩ := reverse n f b hf
  obtain ⟨nz,adm⟩ := harmonic_reverse_axis_admission η N n f b hf.2.1 (Q i) z mem c cn upper
  have weight : H n = fun _ => n+2 := funext (H_eq n)
  have admH : harmonicArchAdmission η (Q i) (H n) := weight.symm ▸ adm
  have slice := fun w => slices w i n admH
  have red : harmonicReducing η (Q i) := ⟨spec.closed i,spec.inv i⟩
  have ir : ∀ Y, Y ≤ Q i → Y ≠ ⊥ → harmonicReducing η Y → Y = Q i :=
    fun Y sub ne hr => spec.irr i Y sub ne hr.1 hr.2
  let t₀ : V₀ n := ⟨z.val,fixed⟩
  have cond (w : P) := harmonic_reverse_exact_level η N hN (k n) I lev (Q i) red ir
    t₀ mem nz w (M w) (A w) (x w i) (slice w) (noLower w)
  let φ := harmonicRealization η (k n) z
  have ha := harmonic_realization_ae η (k n) z
  refine ⟨i,adm,fun w => (cond w).trans (lev w),?_,?_⟩
  · intro p hp good
    exact (harmonic_reverse_good_axis η N n f b hf.2.1 I lev M A (fun w => x w i)
      (Q i) red ir slice t₀ mem φ φ.continuous ha c cn upper p hp good).2
  · exact harmonic_reverse_atkin_axis η N n hN f I lev M A (fun w => x w i)
      (Q i) red ir slice cond t₀ mem φ φ.continuous ha c cn upper

end QuadraticTwists.Hilbert.Hecke
