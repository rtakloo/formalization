import HilbertHarmonicAllSigns
import HilbertHarmonicCompatibleQuarter
import HilbertHarmonicModularDomain
import HilbertHarmonicDomainBoundary
import HilbertHarmonicSlashDecay
import HilbertHarmonicAreaTests

/-! §22, 5092–5097. Whole and fixed-sign quarters for the Petersson new space. -/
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

attribute [local instance] harmonicGammaMeas harmonic_gamma_countable harmonic_gamma_singleton
  harmonic_gamma_action harmonic_area_invariant
local notation "vol" => harmonicHyperbolicArea
include hN in
theorem harmonic_divisible_petersson {Λ : Type} (dvd : (N:ℤ) ∣ D)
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
    ∃ dom, IsFundamentalDomain (harmonicGamma N) dom vol ∧
    let U := fun n => harmonicPeterssonNew N n (harmonicHyperbolicArea.restrict dom)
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
    ∃ tw : ι → ι, Function.Involutive tw ∧
    let cut := fun n : ℕ => 2*((n:ℝ)+2)
    ∀ (_sep : ∀ n (i j : s₀ n), (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) i.val) =
        harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) j.val)) → i = j),

    ∃ χ : ℤˣ, (χ:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p) ∧
    let count := fun (R : (↥N.primeFactors → ℤˣ) → Prop) k =>
      (harmonicSignedClassical N k (U k) R).ncard
    let hit := fun (R : (↥N.primeFactors → ℤˣ) → Prop) k =>
      (harmonicClassicalEvent N k D (h k) (U k) R).ncard
    let all := fun _ : ↥N.primeFactors → ℤˣ => True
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
    (∀ j, ∀ e : ↥S → ℤˣ, patternRoot χ (g j+1) * ∏ p, e p = 1) ∧
    (1/4 ≤ liminf (fun j => (hit all (g j):ℝ) / count all (g j)) atTop) ∧
    ∀ δ : ↥N.primeFactors → ℤˣ,
      let R := fun σ : ↥N.primeFactors → ℤˣ => ∀ p, σ p = δ p
      (∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ᶠ j in atTop,
        lo * cut (g j) ≤ (count R (g j):ℝ) ∧ (count R (g j):ℝ) ≤ hi * cut (g j)) ∧
      1/4 ≤ liminf (fun j => (hit R (g j):ℝ) / count R (g j)) atTop := by
  obtain ⟨eff,⟨dom,hs⟩,tiles,_,int⟩ := harmonic_area_tests N hN (1/2) 1 (by norm_num)
    harmonicModularDomain (harmonic_closed_domain harmonic_modular_cover)
    harmonic_modular_strip harmonic_transform_decay
  refine ⟨dom,hs,?_⟩
  intro U eig adel mult h
  have hh : Tendsto h atTop atTop := by
    apply hh₀.comp
    refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨s₀,member,tw,ht,signs⟩ :=
    harmonic_all_signs (Λ:=Λ) N D hN hD Y₀ dvd A t r data V un ram H x H_eq η ν ρ₀ μ₀
      mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ η₁ m μ hm₁ hμ Q spec support h hh ind principal
      model bern dim products G input
  refine ⟨s₀,member,tw,ht,?_⟩
  intro cut sep
  obtain ⟨forms,e,J,a,ε,cusp,_,_,series,ent,_,_,est⟩ := signs sep
  obtain ⟨_,s₁,original,_,χ,_,hχ,result⟩ :=
    harmonic_trace_cusp_image (Λ:=Unit) N D hN hD Y₀ A t r data V un ram H x H_eq η ν ρ₀ μ₀
      mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ η₁ m μ hm₁ hμ Q spec support h hh ind principal
      model bern dim products G input
  have equal : s₁ = s₀ := funext fun k => Finset.ext fun i =>
    (original k i).trans (member k i).symm
  subst s₁
  obtain ⟨forms',e',_,a',ε',_,_,_,act',_,_,_,series',_⟩ := result sep
  have act (n) (f) (hf : f ∈ forms n) : harmonicAtkinSigns N n f (ε n f) := by
    obtain ⟨i,hi⟩ := (e n).surjective ⟨f,hf⟩
    have eq : (e n i).val = (e' n i).val :=
      harmonic_observable_unique
        ⟨a n (e n i).val,(series n i).2.2.1,(series n i).2.2.2.2.1⟩
        ⟨a' n (e' n i).val,(series' n i).2.2.1,(series' n i).2.2.2.2.1⟩
    rw [← show (e n i).val = f from congrArg Subtype.val hi,(series n i).2.1,
      ← (series' n i).2.1,eq]
    exact act' n _ (e' n i).property
  have trace := harmonic_joint_trace_image N hN s₀ forms e a ε eig
    (fun i p => squarefreeUnit ((A (W₀ p)).label (x (W₀ p) i)).2) act cusp
    (fun n i => ⟨(series n i).2.1,(series n i).2.2.1⟩)
  have fam (n) : harmonicClassicalFamily N n D (U n) (forms n) (a n) (J n) (ε n) := by
    have row := original n
    rw [show H n = fun _ => n+2 from funext (H_eq n)] at row
    refine (harmonic_petersson_coverage Y₀ A x (harmonicGamma N) vol N n D hN eff dom hs tiles
      η Q (s₀ n) row (forms n) (e n) (a n) (J n) (ε n) ?_
      (fun f hf => int dom hs n f _ (cusp n f hf)) (fun i => ent n _ (e n i).property)
      (fun i => (series n i).2.2.2.2.2) (adel n) (mult n) dom hs).1
    intro f hf
    obtain ⟨i,eq,_,tr⟩ := trace n f hf
    exact ⟨i,eq,tr⟩
  refine ⟨χ,hχ,?_⟩
  intro count hit all
  let Z := fun k f => J k f ((k:ℂ)+2)
  let row := fun (R : (↥N.primeFactors → ℤˣ) → Prop) k =>
    (forms k).filter fun f => R (fun p => ε k f p.val)
  have cards (R k) : count R k = (row R k).card ∧
      hit R k = (harmonicFullEvent cut h (row R) Z k).card := by
    obtain ⟨hc,he⟩ := harmonic_intrinsic_counts hN U forms ε J h (fun n => (fam n).1) act
      (fun n f hf => ⟨a n f,cusp n f hf,((fam n).2 f hf).2.1⟩) R k
    unfold count hit
    rw [hc,he,Set.ncard_coe_Finset,Set.ncard_coe_Finset]
    exact ⟨rfl,rfl⟩
  intro ω same classify lift cuspL self collision central cond full family law seriesL C B
    completed C₂ pos tz D₀ L c completed' first last g hg positive
  obtain ⟨whole,fixed⟩ := est ω same classify lift cuspL self collision central cond full family
    law seriesL C B completed C₂ pos tz D₀ L c completed' first last g hg positive
  refine ⟨fun j e => (harmonic_divisible_phase N D hD dvd χ hχ e (g j)).mpr (positive j),?_⟩
  have total : row all = forms := by funext k; simp [row,all]
  simp_rw [show ∀ R k, count R k = (row R k).card from fun R k => (cards R k).1,
    show ∀ R k, hit R k = (harmonicFullEvent cut h (row R) Z k).card from fun R k => (cards R k).2,
    total]
  refine ⟨whole,?_⟩
  intro δ
  have align : row (fun σ => ∀ p, σ p = δ p) =
      fun k => (forms k).filter (fun i => ∀ p : ↥N.primeFactors, ε k i p.val = δ p) := by
    funext k
    unfold row
    exact filter_congr_decidable _ _ _
  rw [align]
  exact fixed δ

end QuadraticTwists.Hilbert.Hecke
