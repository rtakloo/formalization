import HilbertHarmonicFullTupleQuarter
import HilbertHarmonicCompatibleEighth
import HilbertHarmonicHyperbolicArea

/-! §30, 7036–7058. A common hyperbolic area, original family and
analytic input for full sign tuples and the residual sign balance. -/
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


variable (N : ℕ) (D : ℤ) (hN : Squarefree N) (hD : rationalFundamental D)
local notation "S" => patternPrimes N D
local notation "E" => harmonicRatSupport N D
local notation "ι₀" => (fun p : ↥S => harmonicRatPlace (Subtype.val p))
local notation "l" => (fun v : P => N.factorization (harmonicRatNorm v))

local notation "B₀" => D.natAbs.primeFactors
local notation "W₀" => harmonicRatPlace
attribute [local instance] localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
variable (Y₀ : ∀ w : P, HarmonicKirillovData w)
local notation "M" => (fun w => harmonicKirillovPlace w (Y₀ w))

local notation "Cχ" => mellinClass ℚ →* ℂˣ

local notation "Forms" => ({z : ℂ // 0 < Complex.im z} → ℂ)

set_option maxRecDepth 6000
local notation "extU" => harmonicUpperExtension

attribute [local instance] harmonicGammaMeas harmonic_gamma_countable harmonic_gamma_singleton
  harmonic_gamma_action harmonic_area_invariant
local notation "Γ" => harmonicGamma N
local notation "vol" => harmonicHyperbolicArea
include hN in
theorem harmonic_joint_corollary {Λ : Type}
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
        ∀ w, harmonicNewRoots w (M w) (A w) (x w i) (c w) (d w))

    (dom : Set ℂ) (hs : IsFundamentalDomain Γ dom vol)
    (tiles : ∀ p : ℕ, p.Prime → p ∣ N → harmonicPrimeTiling Γ vol p (N/p))
    (int : ∀ n f a, harmonicNormalizedCusp N (2*(n+2)) f a →
      ∀ p : ℕ, p.Prime → p ∣ N → ∀ g : harmonicCuspSubspace (N/p) n,
        IntegrableOn (harmonicPetersson (n+1) (extU f) (extU g.val)) dom vol ∧
        IntegrableOn (harmonicPetersson (n+1) (extU f) (fun z => extU g.val (p*z))) dom vol) :
    let U := fun n => harmonicPeterssonNew N n ((vol).restrict dom)
    let eig := fun i p => (harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) i):ℂ)
    ∀ (_adel : ∀ n f b, harmonicClassicalNew N n (U n) f b →
      ∃ i, harmonicArchAdmission η (Q i) (fun _ => n+2) ∧
        (∀ w, ((A w).label (x w i)).1 = l w) ∧
        ∀ᶠ p : ℕ in cofinite, p.Prime → ¬ p ∣ N →
          b p = (p:ℂ)^(n+1) * (Real.sqrt p:ℂ) * eig i p)
    (_mult : ∀ n f g b c, harmonicClassicalNew N n (U n) f b → harmonicClassicalNew N n (U n) g c →
      (∀ᶠ p : ℕ in cofinite, p.Prime → ¬ p ∣ N → b p = c p) → f = g),
    let h := fun n : ℕ => h₀ (2*((n:ℝ)+2))
    ∃ s₀ : ℕ → Finset ι,
      (∀ n i, i ∈ s₀ n ↔ harmonicArchAdmission η (Q i) (H n) ∧
        ∀ w, ((A w).label (x w i)).1 = l w) ∧

    ∃ χ : ℤˣ, (χ:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p) ∧
    ((∀ n (i j : s₀ n), (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) i.val) =
        harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) j.val)) → i = j) →
    ∀ T : Set ℂ, IsFundamentalDomain Γ T vol →
    let W := fun n => harmonicPeterssonNew N n ((vol).restrict T)
    let K := fun n : ℕ => 2*((n:ℝ)+2)
    let P₀ := fun (δ σ : ↥N.primeFactors → ℤˣ) => ∀ p, σ p = δ p
    let count := fun δ k => (harmonicSignedClassical N k (W k) (P₀ δ)).ncard
    let hit := fun δ k => (harmonicClassicalEvent N k D (h k) (W k) (P₀ δ)).ncard
    let phase := fun (δ : ↥N.primeFactors → ℤˣ) (k : ℕ) =>
      (-1:ℤ)^(k+2) * (Int.sign D * rationalKronecker D (∏ p ∈ S, p) *
        ((∏ p, harmonicResidualSigns N D δ p : ℤˣ):ℤ)) = 1
    (∀ δ k, ∀ f ∈ harmonicSignedClassical N k (W k) (P₀ δ), ∀ b,
      harmonicClassicalNew N k (W k) f b →
      ∃! J, harmonicClassicalTwistRay D b J ∧ (¬phase δ k → J ((k:ℂ)+2) = 0)) ∧
    (∀ δ k, ¬ phase δ k → ∀ f ∈ harmonicSignedClassical N k (W k) (P₀ δ),
      ∀ b J, harmonicClassicalNew N k (W k) f b → harmonicClassicalTwistRay D b J →
        J ((k:ℂ)+2) = 0) ∧

    let root := fun n : ℕ => patternRoot χ (n+1)
    let res := harmonicResidualSigns N D
    let total := fun n R => (harmonicSignedClassical N n (W n) (fun σ => R (res σ))).ncard
    let events := fun n R => (harmonicClassicalEvent N n D (h n) (W n) (fun σ => R (res σ))).ncard

    ∀
    (ω : ℕ → ι → Cχ) (_same : ∀ n, ∀ i ∈ s₀ n, ∀ k ∈ s₀ n, ω n i = ω n k)
    (_classify : ∀ χ : Cχ, Continuous χ → χ ≠ 1 → (∀ z, χ z ^ 2 = 1) →
      ∃ d : ℤ, ∃ hd : rationalFundamental d, d ≠ 1 ∧ χ = harmonicIdeleClass hd Rat.infinitePlace)
    (lift : ℕ → ι → Λ) (cusp : Λ → Prop)
    (_self : ∀ n, ∀ i ∈ s₀ n, ¬ cusp (lift n i) →
      ∃ χ : Cχ, Continuous χ ∧ χ ≠ 1 ∧ (∀ z, ω n i z = χ (z ^ 2) * ω n i z) ∧
        harmonicLiftWitness (fun w => harmonicKirillovPlace w (Y₀ w)) (fun v => x v i) (fun v => x v i) χ)
    (_collision : ∀ n, ∀ i ∈ s₀ n, ∀ k ∈ s₀ n, cusp (lift n i) → cusp (lift n k) → lift n i = lift n k →
      ∃ χ : Cχ, Continuous χ ∧ (∀ z, ω n k z = χ (z ^ 2) * ω n i z) ∧
        harmonicLiftWitness (fun w => harmonicKirillovPlace w (Y₀ w)) (fun v => x v i) (fun v => x v k) χ)
    (central : Λ → ℝ → ℂ) (cond : Λ → ℝ) (full : Λ → ℂ → ℂ)
    (family : ℝ → Finset Λ)
    (_law : ∀ Q u, u ∈ family Q ↔ cusp u ∧ (∀ y : ℝ, 0 < y → central u y = 1) ∧ cond u ≤ Q)
    (_series : ∀ Q, ∀ u ∈ family Q, Differentiable ℂ (full u) ∧
      ∃ f : ℕ → ℂ, f 1 = 1 ∧ ∀ z : ℂ, 1 < z.re → LSeriesHasSum f z (full u z))
    (c : ℝ) (_hc : 0 ≤ c)
    (_completed : ∀ᶠ k in atTop,
      let a := fun i v => harmonicClassAlpha v (harmonicKirillovPlace v (Y₀ v)) (A v) (x v i)
      ∀ i ∈ s₀ k, cusp (lift k i) →
        (∀ y : ℝ, 0 < y → central (lift k i) y = 1) ∧
        ∃ (R : P → ℂ → ℂ) (Q : ℝ) (param : R₀ → Fin 3 → ℝ), let f := full (lift k i)
        harmonicConductorModels N D Q R ∧
        (∀ v, param v = ![1,((2 * H k v:ℕ):ℝ)-1,((2 * H k v:ℕ):ℝ)]) ∧
        cond (lift k i) = Q * (∏ v, ∏ j, (c + |param v j|)) ∧
        adjointDetRay (harmonicRatSupport N D) (a i) R f ∧
        ∃ (ε : ℂ) (H₁ b : ℝ), ‖ε‖ = 1 ∧ 0 ≤ b ∧
        (∀ z : ℂ, -1 < z.re → z.re < 2 → ‖f z‖ ≤ H₁ * Real.exp (b * ‖z‖^2)) ∧
        ∀ z : ℂ, z.re = -1 → z ≠ -1 →
          (Q:ℂ)^(z/2) * adjointGammaFactor (fun v : R₀ => 2 * H k v) z * f z =
            ε * ((Q:ℂ)^((1-z)/2) * adjointGammaFactor (fun v : R₀ => 2 * H k v) (1-z) * f (1-z)))
    (C₂ : ℝ) (_pos : 0 ≤ C₂)
    (_tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        C₂ * (Q*T^(Module.finrank ℚ ℚ))^(adjointTZPower * (1-σ)))

    (_endpoint : ∀ τ : ι → ι, Function.Involutive τ →
      (∀ k, ∀ i ∈ s₀ k, harmonicArchAdmission η (Q (τ i)) (H k) ∧
        ∀ w, x w (τ i) = t w (x w i)) →
      ∃ (D₀ : ℕ → ι → P → ℂ → ℂ) (L : ℕ → ι → ℂ → ℂ) (c : ℕ → ι → ℂ),
      (∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image τ,
      harmonicIndexedEuler E H (fun (_ : ℕ) i w => harmonicClassAlpha w (M w) (A w) (x w i)) k i (D₀ k i) (L k i) (c k i)) ∧
      (∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image τ,
      harmonicImageMV E η ξ s M H (fun (_ : ℕ) i w => harmonicClassAlpha w (M w) (A w) (x w i)) x η₁ (fun _ => Q) m μ k i (D₀ k i) (L k i) (c k i) E ((fun T i => harmonicIncomplete T       (fun w => harmonicClassFirst w (M w) (A w) (x w i))       (fun w => harmonicClassSecond w (M w) (A w) (x w i)) (G i)) E i)) ∧
      (∀ᶠ cut in atTop, ∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image τ,
      harmonicImageMV E η ξ s M H (fun (_ : ℕ) i w => harmonicClassAlpha w (M w) (A w) (x w i)) x η₁ (fun _ => Q) m μ k i (D₀ k i) (L k i) (c k i)
        (adjointCutoff E cut) ((fun T i => harmonicIncomplete T       (fun w => harmonicClassFirst w (M w) (A w) (x w i))       (fun w => harmonicClassSecond w (M w) (A w) (x w i)) (G i)) (adjointCutoff E cut) i))),
    (∀ δ, ∀ g : ℕ → ℕ, StrictMono g → (∀ᶠ j in atTop, phase δ (g j)) →
      (∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ᶠ j in atTop,
        lo * K (g j) ≤ (count δ (g j) : ℝ) ∧ (count δ (g j) : ℝ) ≤ hi * K (g j)) ∧
      1/4 ≤ liminf (fun j => (hit δ (g j):ℝ) / count δ (g j)) atTop) ∧
    ((patternPrimes N D).Nonempty →
    (∀ s : ℤˣ, Tendsto (fun n => (total n (fun r => root n * ∏ p, r p = s) : ℝ) /
        total n (fun _ => True)) atTop (𝓝 (1/2))) ∧
    1/8 ≤ liminf (fun n => (events n (fun _ => True) : ℝ) / total n (fun _ => True)) atTop)) := by

  intro U eig adel mult h
  have hh : Tendsto h atTop atTop := by
    apply hh₀.comp
    refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have tensor (T : Finset P) (ht : E ⊆ T) k i a b :=
    harmonic_product_disk T η Y₀ x H A Q k i (products T ht k i a b)
  have slices := (harmonic_block_slices E η Y₀ x H A Q support tensor).1
  obtain ⟨s₀,original,tw,χ,_,_,inv,_,_,_,_,admitTw,classes,hχ,line,unique,estimate⟩ :=
    harmonic_all_classical_quarter (Λ:=Λ) N D hN hD Y₀ A t r data V un ram H x H_eq η ν ρ₀ μ₀
      mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ η₁ m μ hm₁ hμ Q spec slices h hh ind principal
      model bern dim tensor G input

  obtain ⟨s₁,other,_,_,tw₂,χ₂,_,_,inv₂,_,_,_,_,admitTw₂,classes₂,hχ₂,line₂,_,_,estimates⟩ :=
    harmonic_canonical_patterns (Λ:=Λ) N D hN hD Y₀ A t r data V un ram H x H_eq η ν ρ₀ μ₀
      mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ η₁ m μ hm₁ hμ Q spec support h hh ind principal
      model bern dim products G input

  have rows : s₁ = s₀ := funext fun n => Finset.ext fun i =>
    (other n i).trans (original n i).symm
  subst s₁
  have signsEq : χ₂ = χ := Units.ext (hχ₂.trans hχ.symm)
  subst χ₂
  refine ⟨s₀,original,χ,hχ,?_⟩
  intro sep T ht W K P₀ count hit phase
  have eff := harmonic_effective_gamma N
  let F := fun (n : ℕ) (i : ι) (z : ℂ) => G (tw i) (z - (((n+1:ℕ):ℂ)+1/2))
  have hF : ∀ n, ∀ i ∈ s₀ n, harmonicLineContinuation η N D M A x i (n+1) (F n i) :=
    fun n i hi => (line n i hi).1
  obtain ⟨⟨forms,e,J,a,ε,fam,act,matchJ⟩,_,transfer⟩ :=
    harmonic_compatible_quarter N D hN hD Y₀ A t r data V un ram H x H_eq η ν ρ₀ μ₀
      mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ η₁ m μ hm₁ hμ Q spec support h₀ hh₀ ind principal
      model bern dim products G input Γ vol eff dom hs tiles int adel mult s₀ tw G original
      hF sep T ht
  have vanish (δ k) (hn : ¬ phase δ k) (f) (hf : f ∈ harmonicSignedClassical N k (W k) (P₀ δ)) :
      J k f ((k:ℂ)+2) = 0 := by
    have mem := ((fam k).1 f).mpr hf.1
    obtain ⟨i,hi⟩ := (e k).surjective ⟨f,mem⟩
    obtain ⟨eq,_,labels⟩ := matchJ k i
    rw [hi] at eq labels
    change J k f = F k i.val at eq
    rw [eq]
    apply ((unique s₀ (fun _ => Subset.refl _) F hF).1 k i.val i.property).2
    have sign : (fun p : ↥S => squarefreeUnit ((A (ι₀ p)).label (x (ι₀ p) i.val)).2) =
        harmonicResidualSigns N D δ := by
      funext p
      obtain ⟨σ,law,hσ⟩ := hf.2
      have hp := (mem_filter.mp p.property).1
      have he := harmonic_atkin_unique hN ((fam k).2 f mem).1.2.1 (act k f mem) law p.val
        (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
      change ε k f = _ at labels
      exact (congrFun labels p.val).symm.trans (he.trans (hσ ⟨p.val,hp⟩))
    rw [sign]
    exact harmonic_tuple_negative N D χ hχ δ k hn
  have intrinsic (k f) (hf : f ∈ forms k) (b) (hb : harmonicClassicalNew N k (W k) f b) :
      harmonicClassicalTwistRay D b (J k f) := by
    obtain ⟨new,⟨dj,B,ray⟩,_⟩ := (fam k).2 f hf
    have same := harmonic_packet_unique _ _ _ hb.2.1.2.2.1 new.2.1.2.2.1
    refine ⟨dj,B,fun y hy => ?_⟩
    convert ray y hy using 1
    funext m
    rw [same _ (Nat.succ_pos _)]
  refine ⟨?_,?_,?_⟩
  · intro δ k f hf b hb
    have ray := intrinsic k f (((fam k).1 f).mpr hf.1) b hb
    exact ⟨J k f,⟨ray,fun hn => vanish δ k hn f hf⟩,
      fun _ hx => (harmonic_classical_ray_unique hb.2.1 hb.2.1 hx.1 ray).2⟩
  · intro δ k hn f hf b L hb hl
    have ray := intrinsic k f (((fam k).1 f).mpr hf.1) b hb
    rw [(harmonic_classical_ray_unique hb.2.1 hb.2.1 hl ray).2]
    exact vanish δ k hn f hf

  intro root res total events
  let Y := fun (_ : ℕ) i => G (tw i) (1/2)
  let lab := fun (_ : ℕ) i p => squarefreeUnit ((A (ι₀ p)).label (x (ι₀ p) i)).2
  let Z := fun n f => J n f ((n:ℂ)+2)
  have counts := harmonic_intrinsic_counts hN W forms ε J h (fun n => (fam n).1) act
    (fun n f hf => ⟨a n f,((fam n).2 f hf).1.2.1,((fam n).2 f hf).2.1⟩)
  have all (n) : total n (fun _ => True) = (s₀ n).card ∧
      events n (fun _ => True) = (harmonicFullEvent K h s₀ Y n).card := by
    obtain ⟨hc,he⟩ := counts (fun _ => True) n
    have cf : total n (fun _ => True) = (forms n).card ∧
        events n (fun _ => True) = (harmonicFullEvent K h forms Z n).card := by
      unfold total events K Z
      simp [hc,he,Finset.filter_const]
    rw [cf.1,cf.2]
    constructor
    · simpa using (Fintype.card_congr (e n)).symm
    symm
    unfold harmonicFullEvent
    apply harmonic_classical_filter_card (e n)
    intro i
    change centralThreshold (K n) (h n) < ‖Y n i.val‖ ↔
      centralThreshold (K n) (h n) < ‖J n (e n i).val ((n:ℂ)+2)‖
    rw [(matchJ n i).2.1]

  have separate (n) (i) (hi : i ∈ s₀ n) (k) (hk : k ∈ s₀ n) (same : ∀ v, x v i = x v k) : i = k := by
    refine congrArg Subtype.val (sep n ⟨i,hi⟩ ⟨k,hk⟩ ?_)
    intro p _ _
    exact congrArg (harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p))) (same _)
  intro ω sc classify lift cusp self collision central cond full family familyLaw
    familySeries shift shiftPos completed C₂ pos tz endpoint

  have exactFam := harmonic_coherent_conductor N D Y₀ H hN hD H_eq A t r data x s₀
    (fun n i hi => ((original n i).mp hi).2) separate ω sc classify lift cusp self collision
    central cond full family familyLaw familySeries shift shiftPos completed C₂ pos tz

  obtain ⟨D₀,L,c,indexed,first,last⟩ := endpoint tw inv (fun k i hi =>
    ⟨admitTw k i ((original k i).mp hi).1, classes k i ((original k i).mp hi).1⟩)
  refine ⟨transfer (estimate exactFam D₀ L c indexed first last),?_⟩
  intro big
  obtain ⟨D₂,L₂,c₂,index₂,first₂,last₂⟩ := endpoint tw₂ inv₂ (fun k i hi =>
    ⟨admitTw₂ k i ((original k i).mp hi).1, classes₂ k i ((original k i).mp hi).1⟩)
  have gt : 1 < ∏ p ∈ S, p := by
    obtain ⟨p,hp⟩ := big
    have prime : ∀ j ∈ S, Nat.Prime j :=
      fun j hj => Nat.prime_of_mem_primeFactors (mem_filter.mp hj).1
    exact lt_of_lt_of_le (prime p hp).one_lt (Nat.le_of_dvd
      (prod_pos fun j hj => (prime j hj).pos) (dvd_prod_of_mem _ hp))
  obtain ⟨plus,minus,eighth⟩ := (estimates exactFam D₂ L₂ c₂ index₂ first₂ last₂).2 gt
  have weight : (fun n => ∏ u, 2*(H n u:ℝ)) = K := by
    letI : Unique R₀ := ⟨⟨Rat.infinitePlace⟩,fun _ => Subsingleton.elim _ _⟩
    funext n
    simp only [K,Fintype.prod_unique,H_eq,Nat.cast_add,Nat.cast_ofNat]
  rw [weight] at eighth

  let F₂ := fun (n : ℕ) (i : ι) (z : ℂ) => G (tw₂ i) (z - (((n+1:ℕ):ℂ)+1/2))
  have eq := (unique s₀ (fun _ => Subset.refl _) F₂ (fun n i hi => (line₂ n i hi).1)).1
  have agree : harmonicFullEvent K h s₀ (fun _ i => G (tw₂ i) (1/2)) =
      harmonicFullEvent K h s₀ Y := by
    funext n
    apply filter_congr
    intro i hi
    have same : G (tw₂ i) (1/2) = Y n i :=
      (line₂ n i hi).2.symm.trans ((congrFun (eq n i hi).1 _).trans (line n i hi).2)
    change centralThreshold (K n) (h n) < ‖G (tw₂ i) (1/2)‖ ↔ _
    rw [same]
  rw [agree] at eighth
  constructor
  · intro sgn
    have signs (n) : total n (fun r => root n * ∏ p, r p = sgn) =
        ((s₀ n).filter fun i => root n * ∏ p, lab n i p = sgn).card := by
      have hc := (counts (fun σ => root n * ∏ p, res σ p = sgn) n).1
      unfold total
      rw [hc,Set.ncard_coe_Finset]
      symm
      trans ((forms n).filter fun f => root n * ∏ p, res (fun p => ε n f p.val) p = sgn).card
      swap
      ·
        congr 1
        ext f
        simp only [mem_filter]
      apply harmonic_classical_filter_card (e n)
      intro i
      have flip : lab n i.val = res (fun p => ε n (e n i).val p.val) := by
        rw [(matchJ n i).2.2]
        rfl
      exact iff_of_eq (congrArg (fun q : ↥S → ℤˣ => root n * ∏ p, q p = sgn) flip)
    simp_rw [signs,show ∀ n, total n (fun _ => True) = (s₀ n).card from fun n => (all n).1]
    rcases Int.units_eq_one_or sgn with rfl|rfl
    · exact plus
    exact minus
  simp_rw [show ∀ n, total n (fun _ => True) = (s₀ n).card from fun n => (all n).1,
    show ∀ n, events n (fun _ => True) = _ from fun n => (all n).2]
  exact eighth

end QuadraticTwists.Hilbert.Hecke

