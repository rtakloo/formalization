import HilbertHarmonicPacketForms
import HilbertHarmonicCanonicalPatterns
import HilbertHarmonicClassicalPatterns
import HilbertHarmonicCoherentConductor

/-! §30, lines 7036–7039. Residual patterns on the normalized packet image. -/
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

theorem harmonic_image_index {α β : Type} (s : Finset α) (f : ↥s → β)
    (hf : Function.Injective f) :
    ∃ t : Finset β, ∃ e : ↥s ≃ ↥t, ∀ i, (e i).val = f i := by
  let t := s.attach.image f
  let g : ↥s → ↥t := fun i => ⟨f i,mem_image.mpr ⟨i,mem_attach _ _,rfl⟩⟩
  have bij : Function.Bijective g := by
    refine ⟨fun i j eq => hf (congrArg Subtype.val eq),?_⟩
    intro j
    obtain ⟨i,_,eq⟩ := mem_image.mp j.property
    exact ⟨i,Subtype.ext eq⟩
  exact ⟨t,Equiv.ofBijective g bij,fun _ => rfl⟩

include hN in
theorem harmonic_packet_image_patterns {Λ : Type}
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
    ∃ (tw : ι → ι) (χ : ℤˣ), Function.Involutive tw ∧
      (χ:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p) ∧
    ∀ (_sep : ∀ n (i j : s₀ n), (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) i.val) =
        harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) j.val)) → i = j),
    ∃ (forms : ℕ → Finset Forms) (e : ∀ n, ↥(s₀ n) ≃ ↥(forms n))
      (J : ℕ → Forms → ℂ → ℂ) (a : ℕ → Forms → ℕ → ℂ) (ε : ℕ → Forms → ℕ → ℤˣ),
    (∀ n (i : s₀ n),
      J n (e n i).val = (fun z => G (tw i.val) (z - (((n+1:ℕ):ℂ)+1/2))) ∧
      ε n (e n i).val = (fun p => squarefreeUnit ((A (W₀ p)).label (x (W₀ p) i.val)).2) ∧
      a n (e n i).val 1 = 1 ∧
      (∀ z, HasSum (fun m : ℕ => a n (e n i).val (m+1) *
        Complex.exp (2*Real.pi*Complex.I*((m:ℂ)+1)*z.val)) ((e n i).val z)) ∧
      ∀ z : ℂ, ((n+1:ℕ):ℝ)+3 < z.re → HasSum
        (fun m : ℕ => (rationalKronecker D (m+1):ℂ) * a n (e n i).val (m+1) /
          (↑((m:ℝ)+1):ℂ)^z) (J n (e n i).val z)) ∧
    let Z := fun n j => J n j ((n:ℂ)+2)
    let Y := fun (_ : ℕ) i => G (tw i) (1/2)
    let lab := fun (_ : ℕ) i p => squarefreeUnit ((A (ι₀ p)).label (x (ι₀ p) i)).2
    let labels := fun n j (p : ↥S) => ε n j p.val
    let K := fun n => ∏ u, 2*(H n u:ℝ)
    let cut := fun n : ℕ => 2*((n:ℝ)+2)
    let root := fun n : ℕ => patternRoot χ (n+1)
    (∀ n, ∀ j ∈ forms n, root n * ∏ p, labels n j p = -1 → Z n j = 0) ∧
    (∀ b : ℕ → (↥S → ℤˣ) → Prop,
      let src := fun n => (s₀ n).filter fun i => b n (lab n i)
      let dst := fun n => (forms n).filter fun j => b n (labels n j)
      ∀ n, (src n).card = (dst n).card ∧
        (harmonicFullEvent K h src Y n).card = (harmonicFullEvent cut h dst Z n).card) ∧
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
      harmonicImageMV E η ξ s M H (fun (_ : ℕ) i w => harmonicClassAlpha w (M w) (A w) (x w i)) x η₁ (fun _ => Q) m μ k i (D₀ k i) (L k i) (c k i) E ((fun T i => harmonicIncomplete T       (fun w => harmonicClassFirst w (M w) (A w) (x w i))       (fun w => harmonicClassSecond w (M w) (A w) (x w i)) (G i)) E i))
    (_last : ∀ᶠ cut in atTop, ∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image tw,
      harmonicImageMV E η ξ s M H (fun (_ : ℕ) i w => harmonicClassAlpha w (M w) (A w) (x w i)) x η₁ (fun _ => Q) m μ k i (D₀ k i) (L k i) (c k i)
        (adjointCutoff E cut) ((fun T i => harmonicIncomplete T       (fun w => harmonicClassFirst w (M w) (A w) (x w i))       (fun w => harmonicClassSecond w (M w) (A w) (x w i)) (G i)) (adjointCutoff E cut) i)),
    (∀ e : ↥S → ℤˣ, ∀ f : ℕ → ℕ, StrictMono f →
      (∀ j, root (f j) * ∏ p, e p = 1) →
      1/4 ≤ liminf (fun j => ((harmonicFullEvent cut h (patternRow forms labels e) Z (f j)).card : ℝ) /
        (patternRow forms labels e (f j)).card) atTop) ∧
    (1 < (∏ p ∈ S, p) →
    Tendsto (fun n => (((forms n).filter fun i => root n * ∏ p, labels n i p = 1).card:ℝ) /
      (forms n).card) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n => (((forms n).filter fun i => root n * ∏ p, labels n i p = -1).card:ℝ) /
      (forms n).card) atTop (𝓝 (1/2)) ∧
    1/8 ≤ liminf (fun n => ((harmonicFullEvent cut h forms Z n).card : ℝ) / (forms n).card) atTop) := by
  obtain ⟨s₀,original,_,_,tw,χ,_,_,ht,_,_,_,_,transport,classes,hχ,line,_,negative,estimates⟩ :=
    harmonic_canonical_patterns (Λ:=Λ) N D hN hD Y₀ A t r data V un ram H x H_eq η ν ρ₀ μ₀
      mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ η₁ m μ hm₁ hμ Q spec support h hh ind principal
      model bern dim products G input
  refine ⟨s₀,original,tw,χ,ht,hχ,?_⟩
  have tensor (T : Finset P) (ht : E ⊆ T) k i a b :=
    harmonic_product_disk T η Y₀ x H A Q k i (products T ht k i a b)
  have slices := (harmonic_block_slices E η Y₀ x H A Q support tensor).1
  have build (T : Finset P) (ht : E ⊆ T) (k) :=
    (harmonic_block_disk_realization T η Y₀ x H A Q k spec.orth (tensor T ht k)).2
  have real₀ := fun n => build E (Subset.refl E) n (fun w _ => (M w).B)
  have localInputs := data
  choose χ₀ sq₀ sep₀ cont exh fell irr bls maps using localInputs
  have disk (k j) : harmonicDiskModel (η j) (2*H k j-1) := by
    rw [H_eq,show 2*(k+2)-1 = 2*(k+1)+1 by omega]
    exact model k j
  have admiss (w : E) (i) := harmonic_bernstein_transport w.val (M w.val) (bern w.val) i (irr _ i)
  intro sep
  choose packet u₁ hr orth row using
    harmonic_packet_forms η N D hN hD Y₀ A x H H_eq Q spec s₀ original real₀ v exh fell irr ind
      principal admiss disk (fun n i a w => slices w i n a) χ hχ tw t classes V un ram transport G input
  let fn := fun n (i : s₀ n) =>
    harmonicUpperAxis (n+1) (harmonicRealization η (fun _ => 2*(n+1)+1) (u₁ n i))
  let form := fun n (i : s₀ n) (z : {z : ℂ // 0 < z.im}) =>
    fn n i z.val / harmonicAxisPositive (fn n i) 1
  have inj (n) : Function.Injective (form n) := by
    apply (row n).1
    intro i j eq
    exact sep n i j (fun p hp hd => Complex.ofReal_injective (eq p hp hd))
  choose forms e ev using fun n => harmonic_image_index (s₀ n) (form n) (inj n)
  let ext := fun {β : Type} [One β] (n : ℕ) (b : ↥(s₀ n) → β) (j : Forms) =>
    if hj : j ∈ forms n then b ((e n).symm ⟨j,hj⟩) else 1
  have app {β : Type} [One β] (n : ℕ) (b : ↥(s₀ n) → β) (i : s₀ n) :
      ext n b (e n i).val = b i := by
    simp only [ext,dif_pos (e n i).property,Subtype.coe_eta,Equiv.symm_apply_apply]
  let J := fun n => ext n (fun i z => G (tw i.val) (z - (((n+1:ℕ):ℂ)+1/2)))
  let a := fun n => ext n (fun i m => harmonicAxisPositive (fn n i) m / harmonicAxisPositive (fn n i) 1)
  let ε := fun n => ext n (fun i p => squarefreeUnit ((A (W₀ p)).label (x (W₀ p) i.val)).2)
  let eig₀ := fun n => ext n (fun i p =>
    (harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) i.val):ℂ))
  refine ⟨forms,e,J,a,ε,?_,?_⟩
  · intro n i
    dsimp only [J,a,ε]
    simp only [ext,dif_pos (e n i).property,Subtype.coe_eta,Equiv.symm_apply_apply]
    obtain ⟨_,_,_,expansion,law,_,series⟩ := (row n).2 i
    refine ⟨trivial,trivial,law.1,?_,series⟩
    rw [ev]
    exact expansion
  intro Z Y lab labels K cut root
  have good (n) (i : s₀ n) := app n (fun i p =>
    (harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) i.val):ℂ)) i
  have bad (n) (i : s₀ n) := app n (fun i p =>
    squarefreeUnit ((A (W₀ p)).label (x (W₀ p) i.val)).2) i
  have law : ∀ n, ∀ j ∈ forms n, harmonicEulerRow (a n j)
      (harmonicPrimeClassical N (n+1) (eig₀ n j) (fun p => (ε n j p:ℂ)))
      (harmonicSecondClassical N (n+1)) := by
    intro n j hj
    obtain ⟨i,hi⟩ := (e n).surjective ⟨j,hj⟩
    rw [← show (e n i).val = j from congrArg Subtype.val hi]
    dsimp only [a,eig₀,ε]
    simp only [ext,dif_pos (e n i).property,Subtype.coe_eta,Equiv.symm_apply_apply]
    exact ((row n).2 i).2.2.2.2.1
  have diff : ∀ n, ∀ j ∈ forms n, Differentiable ℂ (J n j) := by
    intro n j hj
    obtain ⟨i,hi⟩ := (e n).surjective ⟨j,hj⟩
    rw [← show (e n i).val = j from congrArg Subtype.val hi]
    dsimp only [J]
    simp only [ext,dif_pos (e n i).property,Subtype.coe_eta,Equiv.symm_apply_apply]
    exact (input n _ (transport n i.val ((original n i.val).mp i.property).1)).1.comp
      (differentiable_id.sub_const _)
  have series : ∀ n, ∀ j ∈ forms n, ∃ C : ℝ, ∀ y : ℝ, C < y → HasSum
      (fun m : ℕ => ((rationalKronecker D (m+1):ℂ) * a n j (m+1)) /
        (↑((m:ℝ)+1):ℂ)^(y:ℂ)) (J n j y) := by
    intro n j hj
    obtain ⟨i,hi⟩ := (e n).surjective ⟨j,hj⟩
    rw [← show (e n i).val = j from congrArg Subtype.val hi]
    dsimp only [a,J]
    simp only [ext,dif_pos (e n i).property,Subtype.coe_eta,Equiv.symm_apply_apply]
    exact ⟨((n+1:ℕ):ℝ)+3, fun y hy => ((row n).2 i).2.2.2.2.2.2 y hy⟩
  obtain ⟨counts,zero,quarters,total⟩ :=
    harmonic_classical_patterns η N D M A x hN s₀ forms e tw G
      (fun n i hi => (line n i hi).1) J a eig₀ ε (fun n i p _ _ => congrFun (good n i) p) (fun n i p _ => congrFun (bad n i) p) law diff series H H_eq h χ
  refine ⟨zero (fun n i hi => (negative n i hi).2),counts,?_⟩
  have mult (n) (i) (hi : i ∈ s₀ n) (k) (hk : k ∈ s₀ n) (same : ∀ v, x v i = x v k) : i = k := by
    refine congrArg Subtype.val (sep n ⟨i,hi⟩ ⟨k,hk⟩ ?_)
    intro p _ _
    exact congrArg (harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p))) (same _)
  intro ω same classify lift cusp self collision central cond full family familyLaw
    familySeries shift shiftPos completed C₂ pos tz D₀ L c indexed first last
  have fam := harmonic_coherent_conductor N D Y₀ H hN hD H_eq A t r data x s₀
    (fun n i hi => ((original n i).mp hi).2) mult ω same classify lift cusp self collision
    central cond full family familyLaw familySeries shift shiftPos completed C₂ pos tz
  obtain ⟨perPattern,whole⟩ := estimates fam D₀ L c indexed first last
  exact ⟨quarters perPattern,total whole⟩

end QuadraticTwists.Hilbert.Hecke
