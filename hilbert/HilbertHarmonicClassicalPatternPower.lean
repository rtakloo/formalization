import HilbertHarmonicClassicalAllPatterns
import HilbertHarmonicClassicalIndex
import HilbertHarmonicPowerDensity

/-! §30, lines 7036–7039. Choose one diverging threshold for a fixed
positive exponent and fixed classical series before selecting spectral witnesses. -/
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



def harmonicPowerBounds (q : ℝ) (rows : ℕ → Finset ι) (Z : ℕ → ι → ℂ)
    (K : ℕ → ℝ) (δ : ℝ) (g : ℕ → ℕ) : Prop :=
  (q ≤ liminf (fun j => (((rows (g j)).filter fun i =>
    Real.log (K (g j)) ^ (-1/2-δ) < ‖Z (g j) i‖).card : ℝ) /
      (rows (g j)).card) atTop) ∧
  q ≤ liminf (fun j => (((rows (g j)).filter fun i => Z (g j) i ≠ 0).card : ℝ) /
      (rows (g j)).card) atTop

theorem harmonic_one_power (rows : ℕ → Finset ι) (Z : ℕ → ι → ℂ)
    (K : ℕ → ℝ) (hk : Tendsto K atTop atTop) (δ : ℝ)
    (g : ℕ → ℕ) (hg : Tendsto g atTop atTop) {q : ℝ}
    (bound : q ≤ liminf (fun j => ((harmonicFullEvent K
      (fun n => δ * Real.sqrt (Real.log (Real.log (K n)))) rows Z (g j)).card : ℝ) /
        (rows (g j)).card) atTop) : harmonicPowerBounds q rows Z K δ g := by
  let events := fun n => harmonicFullEvent K
      (fun n => δ * Real.sqrt (Real.log (Real.log (K n)))) rows Z (g n)
  let t := fun j => (rows (g j)).filter fun i => Real.log (K (g j)) ^ (-1/2-δ) < ‖Z (g j) i‖
  have large := (Real.tendsto_log_atTop.comp (hk.comp hg)).eventually (eventually_ge_atTop (1:ℝ))
  have power : q ≤ liminf (fun j => ((t j).card : ℝ) / (rows (g j)).card) atTop := by
    refine liminf_ratio_mono events t (fun j => rows (g j)) ?_ (fun _ => filter_subset _ _) bound
    filter_upwards [large] with j hj
    unfold events harmonicFullEvent
    rw [central_threshold_power (K := K (g j)) (e := δ) hj]
  refine ⟨power,liminf_ratio_mono t (fun j => (rows (g j)).filter fun i => Z (g j) i ≠ 0)
    (fun j => rows (g j)) ?_ (fun _ => filter_subset _ _) power⟩
  filter_upwards [large] with j hj
  intro i hi
  obtain ⟨mem,gt⟩ := mem_filter.mp hi
  have pos : 0 < Real.log (K (g j)) := lt_of_lt_of_le zero_lt_one hj
  exact mem_filter.mpr ⟨mem,norm_pos_iff.mp ((Real.rpow_pos_of_pos pos _).trans gt)⟩

local notation "Forms" => ({z : ℂ // 0 < Complex.im z} → ℂ)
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

include hN in
theorem harmonic_classical_pattern_power {Λ : Type}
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
    (forms : ℕ → Finset Forms)
    (J : ℕ → Forms → ℂ → ℂ) (a eig₀ : ℕ → Forms → ℕ → ℂ) (ε : ℕ → Forms → ℕ → ℤˣ)
    (expansion : ∀ n, ∀ j ∈ forms n, ∀ z, HasSum (fun m : ℕ =>
      a n j (m+1) * Complex.exp (2*Real.pi*Complex.I*((m:ℂ)+1)*z.val)) (j z))
    (law : ∀ n, ∀ j ∈ forms n, harmonicEulerRow (a n j)
      (harmonicPrimeClassical N (n+1) (eig₀ n j) (fun p => (ε n j p:ℂ)))
      (harmonicSecondClassical N (n+1)))
    (diff : ∀ n, ∀ j ∈ forms n, Differentiable ℂ (J n j))
    (series : ∀ n, ∀ j ∈ forms n, ∃ C : ℝ, ∀ y : ℝ, C < y → HasSum
      (fun m : ℕ => ((rationalKronecker D (m+1):ℂ) * a n j (m+1)) /
        (↑((m:ℝ)+1):ℂ)^(y:ℂ)) (J n j y))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ s₀ : ℕ → Finset ι,
      (∀ n i, i ∈ s₀ n ↔ harmonicArchAdmission η (Q i) (H n) ∧
        ∀ w, ((A w).label (x w i)).1 = l w) ∧
    ∃ (tw : ι → ι) (χ : ℤˣ), Function.Involutive tw ∧
      (χ:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p) ∧
    ∀ (adel : ∀ n, ↥(forms n) → ↥(s₀ n)) (_onto : ∀ n, Function.Surjective (adel n))
    (_prime : ∀ n (j : forms n), ∀ p : ℕ, p.Prime → a n j.val p =
      harmonicPrimeClassical N (n+1)
        (fun q => (harmonicEigen (W₀ q) (M (W₀ q)) (A (W₀ q)) (x (W₀ q) (adel n j).val):ℂ))
        (fun q => (squarefreeUnit ((A (W₀ q)).label (x (W₀ q) (adel n j).val)).2:ℂ)) p),
    ∃ e : ∀ n, ↥(s₀ n) ≃ ↥(forms n), (∀ n i, adel n (e n i) = i) ∧
    let Z := fun n j => J n j ((n:ℂ)+2)
    let labels := fun n j (p : ↥S) => ε n j p.val
    let cut := fun n : ℕ => 2*((n:ℝ)+2)
    let root := fun n : ℕ => patternRoot χ (n+1)
    (∀ n, ∀ j ∈ forms n, root n * ∏ p, labels n j p = -1 → Z n j = 0) ∧
    ∀
    (_mult : ∀ n, ∀ i ∈ s₀ n, ∀ k ∈ s₀ n, (∀ v, x v i = x v k) → i = k)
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
    (D₀ : ℕ → ι → P → ℂ → ℂ) (L : ℕ → ι → ℂ → ℂ) (c : ℕ → ι → ℂ)
    (_completed : ∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image tw,
      harmonicIndexedEuler E H (fun (_ : ℕ) i w => harmonicClassAlpha w (M w) (A w) (x w i)) k i (D₀ k i) (L k i) (c k i))
    (_first : ∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image tw,
      harmonicImageMV E η ξ s M H (fun (_ : ℕ) i w => harmonicClassAlpha w (M w) (A w) (x w i)) x η₁ (fun _ => Q) m μ k i (D₀ k i) (L k i) (c k i) E ((fun T i => harmonicIncomplete T       (fun w => harmonicClassFirst w (M w) (A w) (x w i))       (fun w => harmonicClassSecond w (M w) (A w) (x w i)) (G i)) E i))
    (_last : ∀ᶠ cut in atTop, ∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image tw,
      harmonicImageMV E η ξ s M H (fun (_ : ℕ) i w => harmonicClassAlpha w (M w) (A w) (x w i)) x η₁ (fun _ => Q) m μ k i (D₀ k i) (L k i) (c k i)
        (adjointCutoff E cut) ((fun T i => harmonicIncomplete T       (fun w => harmonicClassFirst w (M w) (A w) (x w i))       (fun w => harmonicClassSecond w (M w) (A w) (x w i)) (G i)) (adjointCutoff E cut) i)),
    (∀ b : ↥S → ℤˣ, ∀ g : ℕ → ℕ, StrictMono g →
      (∀ j, root (g j) * ∏ p, b p = 1) →
      harmonicPowerBounds (1/4) (patternRow forms labels b) Z cut δ g) ∧
    (1 < (∏ p ∈ S, p) → harmonicPowerBounds (1/8) forms Z cut δ id) := by
  let cut := fun n : ℕ => 2*((n:ℝ)+2)
  have hk : Tendsto cut atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    dsimp [cut]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  let h := fun n => δ * Real.sqrt (Real.log (Real.log (cut n)))
  have hh : Tendsto h atTop atTop := central_threshold_power_tendsto hk hδ
  obtain ⟨s₀,original,tw,χ,ht,hχ,result⟩ :=
    harmonic_classical_all_patterns (Λ:=Λ) (κ:=Forms) N D hN hD Y₀ A t r data V un ram H x H_eq
      η ν ρ₀ μ₀ mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ η₁ m μ hm₁ hμ Q spec support h hh ind
      principal model bern dim products G input
  refine ⟨s₀,original,tw,χ,ht,hχ,?_⟩
  intro adel onto prime
  obtain ⟨e,back,good,bad⟩ := harmonic_classical_index N s₀ forms adel onto
    (fun i p => (harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) i):ℂ))
    (fun i p => squarefreeUnit ((A (W₀ p)).label (x (W₀ p) i)).2)
    a eig₀ ε law expansion prime
  obtain ⟨neg,_,estimates⟩ := result forms e J a eig₀ ε good bad law diff series
  refine ⟨e,back,?_⟩
  intro Z labels K root
  refine ⟨neg,?_⟩
  intro mult ω same classify lift cusp self collision central cond full family familyLaw
    familySeries shift shiftPos completed C₂ pos tz D₀ L c indexed first last
  obtain ⟨per,whole⟩ := estimates mult ω same classify lift cusp self collision central cond full
    family familyLaw familySeries shift shiftPos completed C₂ pos tz D₀ L c indexed first last
  exact ⟨fun b g hg ok => harmonic_one_power (patternRow forms labels b) Z cut hk δ g
    hg.tendsto_atTop (per b g hg ok),fun residual => harmonic_one_power forms Z cut hk δ id
      tendsto_id (whole residual).2.2⟩

end QuadraticTwists.Hilbert.Hecke
