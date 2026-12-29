import HilbertHarmonicNormalizedCuspImage
import HilbertHarmonicClassicalCorollary

/-! §22, lines 5093–5094. Sign patterns at all primes of N on the normalized cusp image. -/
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

include hN in
theorem harmonic_all_signs {Λ : Type} (dvd : (N:ℤ) ∣ D)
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
    (h : ℕ → ℝ) (hh : Tendsto h atTop atTop)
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
    ∃ s₀ : ℕ → Finset ι,
      (∀ n i, i ∈ s₀ n ↔ harmonicArchAdmission η (Q i) (H n) ∧
        ∀ w, ((A w).label (x w i)).1 = l w) ∧
    ∃ tw : ι → ι, Function.Involutive tw ∧
    let cut := fun n : ℕ => 2*((n:ℝ)+2)
    let Y := fun (_ : ℕ) i => G (tw i) (1/2)
    ∀ (_sep : ∀ n (i j : s₀ n), (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) i.val) =
        harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) j.val)) → i = j),
    ∃ (forms : ℕ → Finset Forms) (e : ∀ n, ↥(s₀ n) ≃ ↥(forms n))
      (J : ℕ → Forms → ℂ → ℂ) (a : ℕ → Forms → ℕ → ℂ) (ε : ℕ → Forms → ℕ → ℤˣ),
    let prime := fun (n : ℕ) (i : s₀ n) => harmonicPrimeClassical N (n+1)
      (fun p => (harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) i.val):ℂ))
      (fun p => (squarefreeUnit ((A (W₀ p)).label (x (W₀ p) i.val)).2:ℂ))
    let second := fun n => harmonicSecondClassical N (n+1)
    (∀ n, ∀ f ∈ forms n, harmonicNormalizedCusp N (2*(n+2)) f (a n f)) ∧
    (∀ n, ∀ f : Forms, f ∈ forms n ↔ ∃ i : s₀ n, harmonicObservable (prime n i) (second n) f) ∧
    (∀ n,
      let k := fun _ : R₀ => 2*(n+1)+1
      let sat := fun (i : ι) (q : Places (mixedPrimeSet E) (∏ j, 2*(H n j:ℝ))) =>
        2 * (harmonicClassAlpha (goodPlace q) (M (goodPlace q)) (A (goodPlace q))
          (x (goodPlace q) i) : ℂ).re
      ∃ (T : PacketModel E mixedTraceChar (fun w _ => M w) (fun w _ => x w)
           (s₀ n) (fun _ => 0) sat η k (Lp ℂ 2 (traceVolume F₀ η)))
        (u : ↥(s₀ n) → harmonicFiniteSmooth η k),
      T.ρ = traceRight F₀ η ∧ Orthonormal ℂ (fun i => (u i).val) ∧
      ∀ i : s₀ n,
        let b := fun w : E => harmonicAxisNew M A (fun w => x w i.val) w
        let f := harmonicUpperAxis (n+1) (harmonicRealization η k (u i))
        (u i).val = T.vector i (fun w => (‖b w‖ : ℂ)⁻¹ • b w) ∧
        (u i).val ∈ Q i.val ∧
        (u i).val ∈ KLFixed η (harmonicArchSpace η k) (wwLevelIdeal E (fun w => l w.val)) ∧
        harmonicAxisPositive f 1 ≠ 0 ∧
        (e n i).val = (fun z => f z.val / harmonicAxisPositive f 1) ∧
        a n (e n i).val = (fun m => harmonicAxisPositive f m / harmonicAxisPositive f 1)) ∧
    (∀ n (i : s₀ n),
      J n (e n i).val = (fun z => G (tw i.val) (z - (((n+1:ℕ):ℂ)+1/2))) ∧
      ε n (e n i).val = (fun p => squarefreeUnit ((A (W₀ p)).label (x (W₀ p) i.val)).2) ∧
      harmonicEulerRow (a n (e n i).val) (prime n i) (second n) ∧
      a n (e n i).val 1 = 1 ∧
      (∀ z, HasSum (fun m : ℕ => a n (e n i).val (m+1) *
        Complex.exp (2*Real.pi*Complex.I*((m:ℂ)+1)*z.val)) ((e n i).val z)) ∧
      ∀ z : ℂ, ((n+1:ℕ):ℝ)+3 < z.re → HasSum
        (fun m : ℕ => (rationalKronecker D (m+1):ℂ) * a n (e n i).val (m+1) /
          (↑((m:ℝ)+1):ℂ)^z) (J n (e n i).val z)) ∧
    (∀ n, ∀ j ∈ forms n, Differentiable ℂ (J n j)) ∧
    let Z := fun n j => J n j ((n:ℂ)+2)
    (∀ n, ∀ j ∈ forms n, (-1:ℤ)^(n+2)*D < 0 → Z n j = 0) ∧
    (∀ pattern : (↥N.primeFactors → ℤˣ) → Prop,
      let src := fun n => (s₀ n).filter fun i => pattern
        (fun p => squarefreeUnit ((A (W₀ p.val)).label (x (W₀ p.val) i)).2)
      let dst := fun n => (forms n).filter fun j => pattern (fun p => ε n j p.val)
      ∀ n, (src n).card = (dst n).card ∧
        (harmonicFullEvent cut h src Y n).card = (harmonicFullEvent cut h dst Z n).card) ∧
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
    (_familyLaw : ∀ Q u, u ∈ family Q ↔ cusp u ∧ (∀ y : ℝ, 0 < y → central u y = 1) ∧ cond u ≤ Q)
    (_familySeries : ∀ Q, ∀ u ∈ family Q, Differentiable ℂ (full u) ∧
      ∃ f : ℕ → ℂ, f 1 = 1 ∧ ∀ z : ℂ, 1 < z.re → LSeriesHasSum f z (full u z))
    (C B : ℝ)
    (_completed : ∀ᶠ k in atTop,
      let a := fun i v => harmonicClassAlpha v (harmonicKirillovPlace v (Y₀ v)) (A v) (x v i)
      ∀ i ∈ s₀ k, cusp (lift k i) →
        (∀ y : ℝ, 0 < y → central (lift k i) y = 1) ∧ cond (lift k i) ≤ C * ((fun n => ∏ j : R₀, 2*(H n j:ℝ)) k)^2 ∧
        ∃ R : P → ℂ → ℂ, let f := full (lift k i)
        adjointDetModels (harmonicRatSupport N D) (fun v z => R v (adjointPrimePower v z)) ∧
        adjointDetRay (harmonicRatSupport N D) (a i) R f ∧
        ∃ (ε : ℂ) (N H₁ b : ℝ), ‖ε‖ = 1 ∧ 1 ≤ N ∧ N ≤ B ∧ 0 ≤ b ∧
        (∀ z : ℂ, -1 < z.re → z.re < 2 → ‖f z‖ ≤ H₁ * Real.exp (b * ‖z‖^2)) ∧
        ∀ z : ℂ, z.re = -1 → z ≠ -1 →
          (N:ℂ)^(z/2) * adjointGammaFactor (fun v : R₀ => 2 * H k v) z * f z =
            ε * ((N:ℂ)^((1-z)/2) * adjointGammaFactor (fun v : R₀ => 2 * H k v) (1-z) * f (1-z)))
    (C₂ : ℝ) (_pos : 0 ≤ C₂)
    (_tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        C₂ * (Q*T^(Module.finrank ℚ ℚ))^(adjointTZPower * (1-σ)))
    (D₀ : ℕ → ι → P → ℂ → ℂ) (L : ℕ → ι → ℂ → ℂ) (c : ℕ → ι → ℂ)
    (_completed : ∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image tw,
      harmonicIndexedEuler E H (fun (_ : ℕ) i w => harmonicClassAlpha w (M w) (A w) (x w i)) k i (D₀ k i) (L k i) (c k i))
    (_first : ∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image tw,
      harmonicImageMV E η ξ s M H (fun (_ : ℕ) i w => harmonicClassAlpha w (M w) (A w) (x w i))
        x η₁ (fun _ => Q) m μ k i (D₀ k i) (L k i) (c k i) E ((fun T i => harmonicIncomplete T
          (fun w => harmonicClassFirst w (M w) (A w) (x w i))
          (fun w => harmonicClassSecond w (M w) (A w) (x w i)) (G i)) E i))
    (_last : ∀ᶠ cut in atTop, ∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image tw,
      harmonicImageMV E η ξ s M H (fun (_ : ℕ) i w => harmonicClassAlpha w (M w) (A w) (x w i))
        x η₁ (fun _ => Q) m μ k i (D₀ k i) (L k i) (c k i)
        (adjointCutoff E cut) ((fun T i => harmonicIncomplete T
          (fun w => harmonicClassFirst w (M w) (A w) (x w i))
          (fun w => harmonicClassSecond w (M w) (A w) (x w i)) (G i)) (adjointCutoff E cut) i)),
    ∀ g : ℕ → ℕ, StrictMono g → (∀ j, 0 < (-1:ℤ)^(g j+2)*D) →
    (1/4 ≤ liminf (fun j => ((harmonicFullEvent cut h forms Z (g j)).card : ℝ) /
        (forms (g j)).card) atTop) ∧
    ∀ δ : ↥N.primeFactors → ℤˣ,
      let dst := fun k => (forms k).filter (fun i => ∀ p : ↥N.primeFactors, ε k i p.val = δ p)
      (∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ᶠ j in atTop,
        lo * cut (g j) ≤ ((dst (g j)).card : ℝ) ∧ ((dst (g j)).card : ℝ) ≤ hi * cut (g j)) ∧
      1/4 ≤ liminf (fun j => ((harmonicFullEvent cut h dst Z (g j)).card : ℝ) /
        (dst (g j)).card) atTop := by
  have tensor (T : Finset P) (ht : E ⊆ T) k i a b :=
    harmonic_product_disk T η Y₀ x H A Q k i (products T ht k i a b)
  have slices := (harmonic_block_slices E η Y₀ x H A Q support tensor).1
  obtain ⟨s₀,original,tw,ht,applySigns⟩ :=
    harmonic_classical_corollary (Λ:=Λ) (κ:=Forms) N D hN hD Y₀ dvd A t r data V un ram H x H_eq η ν ρ₀ μ₀
      mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ η₁ m μ hm₁ hμ Q spec slices h hh ind principal
      model bern dim tensor G input
  -- Values outside the admitted spectrum are immaterial. Complete them
  -- by zero when necessary so that every translated continuation is entire.
  let G' := fun i => if Differentiable ℂ (G i) then G i else (fun _ : ℂ => (0:ℂ))
  have ent (i) : Differentiable ℂ (G' i) := by
    unfold G'
    split
    · assumption
    exact differentiable_const _
  obtain ⟨s₁,original',tw',_,_,_,result⟩ :=
    harmonic_normalized_cusp_image (Λ:=Λ) N D hN hD Y₀ A t r data V un ram H x H_eq η ν ρ₀ μ₀
      mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ η₁ m μ hm₁ hμ Q spec support h hh ind principal
      model bern dim products G' (by
        intro k i hi
        simpa only [G',if_pos (input k i hi).1] using input k i hi)
  have same : s₁ = s₀ := funext fun k => Finset.ext fun i =>
    (original' k i).trans (original k i).symm
  subst s₁
  refine ⟨s₀,original,tw,ht,?_⟩
  intro cut Y sep
  obtain ⟨forms,e,J,a,ε,cusp,obs,packet,rows,_⟩ := result sep
  let eig := fun (n : ℕ) (j : Forms) (p : ℕ) => if hj : j ∈ forms n then
    (harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p))
      (x (W₀ p) ((e n).symm ⟨j,hj⟩).val):ℂ) else 0
  have eigen (n) (i : s₀ n) : eig n (e n i).val = fun p =>
      (harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) i.val):ℂ) := by
    funext p
    simp [eig,(e n i).property]
  have law (n) (j) (hj : j ∈ forms n) : harmonicEulerRow (a n j)
      (harmonicPrimeClassical N (n+1) (eig n j) (fun p => (ε n j p:ℂ)))
      (harmonicSecondClassical N (n+1)) := by
    obtain ⟨i,hi⟩ := (e n).surjective ⟨j,hj⟩
    rw [← show (e n i).val = j from congrArg Subtype.val hi,eigen,(rows n i).2.1]
    exact (rows n i).2.2.1
  have diff (n) (j) (hj : j ∈ forms n) : Differentiable ℂ (J n j) := by
    obtain ⟨i,hi⟩ := (e n).surjective ⟨j,hj⟩
    rw [← show (e n i).val = j from congrArg Subtype.val hi,(rows n i).1]
    exact (ent _).comp (differentiable_id.sub_const _)
  obtain ⟨ident,vanish,transport,est⟩ := applySigns forms e J a eig ε
    (fun n i p _ _ => congrFun (eigen n i) p)
    (fun n i p _ => congrFun (rows n i).2.1 p) law diff (by
      intro n j hj
      obtain ⟨i,hi⟩ := (e n).surjective ⟨j,hj⟩
      rw [← show (e n i).val = j from congrArg Subtype.val hi]
      exact ⟨((n+1:ℕ):ℝ)+3,fun y hy => (rows n i).2.2.2.2.2 y hy⟩)
  refine ⟨forms,e,J,a,ε,?_⟩
  intro prime second
  refine ⟨cusp,obs,packet,fun n i => ⟨ident n i,(rows n i).2⟩,diff,vanish,transport,est ?_⟩
  intro n i hi k hk same
  exact congrArg Subtype.val (sep n ⟨i,hi⟩ ⟨k,hk⟩ fun p _ _ =>
    congrArg (harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p))) (same _))

end QuadraticTwists.Hilbert.Hecke
