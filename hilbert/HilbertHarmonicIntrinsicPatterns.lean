import HilbertHarmonicTraceCuspImage
import HilbertHarmonicPeterssonNew
import HilbertHarmonicClassicalImage
import HilbertHarmonicIntrinsicQuarter

/-! §30, 7036–7039. Residual signs on the intrinsic Petersson newforms. -/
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
include hN in
theorem harmonic_intrinsic_patterns {Λ : Type}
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
    (Γ : Type) [Group Γ] [Countable Γ] [MeasurableSpace Γ]
    [MulAction Γ ℂ] [MeasurableSMul Γ ℂ] (vol : Measure ℂ) [SMulInvariantMeasure Γ ℂ vol]
    (eff : harmonicEffectiveLevel Γ N) (dom : Set ℂ) (hs : IsFundamentalDomain Γ dom vol)
    (tiles : ∀ p : ℕ, p.Prime → p ∣ N → harmonicPrimeTiling Γ vol p (N/p))
    (int : ∀ n f a, harmonicNormalizedCusp N (2*(n+2)) f a →
      ∀ p : ℕ, p.Prime → p ∣ N → ∀ g : harmonicCuspSubspace (N/p) n,
        IntegrableOn (harmonicPetersson (n+1) (extU f) (extU g.val)) dom vol ∧
        IntegrableOn (harmonicPetersson (n+1) (extU f) (fun z => extU g.val (p*z))) dom vol) :
    let U := fun n => harmonicPeterssonNew N n (vol.restrict dom)
    let eig := fun i p => (harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) i):ℂ)
    ∀ (_adel : ∀ n f b, harmonicClassicalNew N n (U n) f b →
      ∃ i, harmonicArchAdmission η (Q i) (fun _ => n+2) ∧
        (∀ w, ((A w).label (x w i)).1 = l w) ∧
        ∀ᶠ p : ℕ in cofinite, p.Prime → ¬ p ∣ N →
          b p = (p:ℂ)^(n+1) * (Real.sqrt p:ℂ) * eig i p)
    (_mult : ∀ n f g b c, harmonicClassicalNew N n (U n) f b → harmonicClassicalNew N n (U n) g c →
      (∀ᶠ p : ℕ in cofinite, p.Prime → ¬ p ∣ N → b p = c p) → f = g),
    let h := fun n : ℕ => h₀ (2*((n:ℝ)+2))
    let G₀ := fun i => if Differentiable ℂ (G i) then G i else (fun _ : ℂ => (0:ℂ))
    (∀ n i, harmonicArchAdmission η (Q i) (H n) → G₀ i = G i) ∧
    ∃ s₀ : ℕ → Finset ι,
      (∀ n i, i ∈ s₀ n ↔ harmonicArchAdmission η (Q i) (H n) ∧
        ∀ w, ((A w).label (x w i)).1 = l w) ∧
    ∃ (tw : ι → ι) (χ : ℤˣ), Function.Involutive tw ∧
      (χ:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p) ∧
    ∀ (_sep : ∀ n (i j : s₀ n), (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) i.val) =
        harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) j.val)) → i = j),
    let root := fun n : ℕ => patternRoot χ (n+1)
    let res := fun (σ : ↥N.primeFactors → ℤˣ) (p : ↥S) => σ ⟨p.val,(mem_filter.mp p.property).1⟩
    let count := fun n R => (harmonicSignedClassical N n (U n) (fun σ => R (res σ))).ncard
    let hit := fun n R => (harmonicClassicalEvent N n D (h n) (U n) (fun σ => R (res σ))).ncard
    (∀ n f b, harmonicClassicalNew N n (U n) f b →
      (∃ σ, harmonicAtkinSigns N n f σ) ∧ (∃! L, harmonicClassicalTwistRay D b L) ∧
      ∀ σ L, harmonicAtkinSigns N n f σ → harmonicClassicalTwistRay D b L →
        root n * (∏ p : ↥S, σ p.val) = -1 → L ((n:ℂ)+2) = 0) ∧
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
    (D₀ : ℕ → ι → P → ℂ → ℂ) (L : ℕ → ι → ℂ → ℂ) (c : ℕ → ι → ℂ)
    (_completed : ∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image tw,
      harmonicIndexedEuler E H (fun (_ : ℕ) i w => harmonicClassAlpha w (M w) (A w) (x w i)) k i (D₀ k i) (L k i) (c k i))
    (_first : ∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image tw,
      harmonicImageMV E η ξ s M H (fun (_ : ℕ) i w => harmonicClassAlpha w (M w) (A w) (x w i)) x η₁ (fun _ => Q) m μ k i (D₀ k i) (L k i) (c k i) E ((fun T i => harmonicIncomplete T       (fun w => harmonicClassFirst w (M w) (A w) (x w i))       (fun w => harmonicClassSecond w (M w) (A w) (x w i)) (G₀ i)) E i))
    (_last : ∀ᶠ cut in atTop, ∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image tw,
      harmonicImageMV E η ξ s M H (fun (_ : ℕ) i w => harmonicClassAlpha w (M w) (A w) (x w i)) x η₁ (fun _ => Q) m μ k i (D₀ k i) (L k i) (c k i)
        (adjointCutoff E cut) ((fun T i => harmonicIncomplete T       (fun w => harmonicClassFirst w (M w) (A w) (x w i))       (fun w => harmonicClassSecond w (M w) (A w) (x w i)) (G₀ i)) (adjointCutoff E cut) i)),
    (∀ δ : ↥S → ℤˣ, ∀ g : ℕ → ℕ, StrictMono g →
      (∀ j, root (g j) * ∏ p, δ p = 1) →
      1/4 ≤ liminf (fun j => (hit (g j) (fun r => r = δ) : ℝ) /
        count (g j) (fun r => r = δ)) atTop) ∧
    (1 < (∏ p ∈ S, p) →
      (∀ s : ℤˣ, Tendsto (fun n => (count n (fun r => root n * ∏ p, r p = s) : ℝ) /
        count n (fun _ => True)) atTop (𝓝 (1/2))) ∧
      1/8 ≤ liminf (fun n => (hit n (fun _ => True) : ℝ) / count n (fun _ => True)) atTop) := by
  intro U eig adel mult h G₀
  have hh : Tendsto h atTop atTop := by
    apply hh₀.comp
    refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨same,s₀,original,tw,χ,ht,hχ,result⟩ :=
    harmonic_trace_cusp_image (Λ:=Λ) N D hN hD Y₀ A t r data V un ram H x H_eq η ν ρ₀ μ₀
      mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ η₁ m μ hm₁ hμ Q spec support h hh ind principal
      model bern dim products G input
  refine ⟨same,s₀,original,tw,χ,ht,hχ,?_⟩
  intro sep root res count hit
  obtain ⟨forms,e,J,a,ε,_,trace,ent,act,cusp,_,_,series,zero,_,bounds⟩ := result sep
  have fam (n) : harmonicClassicalFamily N n D (U n) (forms n) (a n) (J n) (ε n) := by
    have row := original n
    rw [show H n = fun _ => n+2 from funext (H_eq n)] at row
    refine (harmonic_trace_family Y₀ A x N n D (U n) η Q (s₀ n) row (forms n) (e n)
      (a n) (J n) (ε n) ?_ (fun j => harmonicCuspSubspace j n) dom vol
      (harmonic_trace_classical_new Γ vol N n eff dom hs tiles)
      (fun f hf => int n f _ (cusp n f hf)) (fun i => ent n _ (e n i).property)
      (fun i => (series n i).2.2.2.2.2) (adel n) (mult n)).1
    intro f hf
    obtain ⟨i,hi⟩ := (e n).surjective ⟨f,hf⟩
    have eq : (e n i).val = f := congrArg Subtype.val hi
    exact ⟨i,eq,eq ▸ (trace n i).1⟩
  constructor
  · intro n f b hb
    have hf := ((fam n).1 f).mpr ⟨b,hb⟩
    obtain ⟨new,ray,_⟩ := (fam n).2 f hf
    have eq := harmonic_packet_unique (a n f) b f new.2.1.2.2.1 hb.2.1.2.2.1
    have uniq (L) (hl : harmonicClassicalTwistRay D b L) : L = J n f :=
      (harmonic_classical_ray_unique hb.2.1 new.2.1 hl ray).2
    refine ⟨⟨_,act n f hf⟩,⟨J n f,⟨ray.1,?_⟩,uniq⟩,?_⟩
    · obtain ⟨C,ser⟩ := ray.2
      refine ⟨C,fun y hy => ?_⟩
      convert ser y hy using 1
      funext m
      rw [eq _ (Nat.succ_pos _)]
    intro σ L op hl neg
    rw [uniq L hl]
    apply zero n f hf
    have sameSign (p : ↥S) : ε n f p.val = σ p.val :=
      harmonic_atkin_unique hN hb.2.1 (act n f hf) op p.val
        (Nat.prime_of_mem_primeFactors (mem_filter.mp p.property).1)
        (Nat.dvd_of_mem_primeFactors (mem_filter.mp p.property).1)
    exact (congrArg (fun t => root n * t) (Finset.prod_congr rfl (fun p _ => sameSign p))).trans neg
  intro ω sc classify lift cus self collision central cond full family familyLaw
    familySeries shift shiftPos completed C₂ pos tz D₀ L c indexed first last
  obtain ⟨quarter,total⟩ := bounds ω sc classify lift cus self collision central cond full family
    familyLaw familySeries shift shiftPos completed C₂ pos tz D₀ L c indexed first last
  have cover' := fun n => (fam n).1
  have ray (n) (f) (hf : f ∈ forms n) : ∃ b, harmonicNormalizedCusp N (2*(n+2)) f b ∧ harmonicClassicalTwistRay D b (J n f) := Exists.intro (a n f)
    (And.intro (cusp n f hf) ((fam n).2 f hf).2.1)
  constructor
  · intro δ g hg good
    exact (harmonic_intrinsic_restriction hN U forms ε J h cover' act ray S
      (filter_subset _ _) δ g).symm ▸ quarter δ g hg good
  intro big
  obtain ⟨plus,minus,eighth⟩ := total big
  have counts := harmonic_intrinsic_counts hN U forms ε J h cover' act ray
  have all (n) : count n (fun _ => True) = (forms n).card ∧
      hit n (fun _ => True) = (harmonicFullEvent (fun k => 2*((k:ℝ)+2)) h forms
        (fun k f => J k f ((k:ℂ)+2)) n).card := by
    obtain ⟨hc,he⟩ := counts (fun _ => True) n
    unfold count hit
    simp [hc,he,Finset.filter_const]
  constructor
  · intro s
    have signs (n) : count n (fun r => root n * ∏ p, r p = s) =
        ((forms n).filter fun f => root n * ∏ p : ↥S, ε n f p.val = s).card := by
      have hc := (counts (fun σ => root n * ∏ p, res σ p = s) n).1
      unfold count
      rw [hc,Set.ncard_coe_Finset]
      congr 1
      ext f
      simp [res]
    simp_rw [signs,show ∀ n, count n (fun _ => True) = (forms n).card from fun n => (all n).1]
    rcases Int.units_eq_one_or s with rfl|rfl
    · exact plus
    exact minus
  simp_rw [show ∀ n, count n (fun _ => True) = (forms n).card from fun n => (all n).1,
    show ∀ n, hit n (fun _ => True) = _ from fun n => (all n).2]
  exact eighth

end QuadraticTwists.Hilbert.Hecke
