import HilbertHarmonicExactPatterns
import HilbertHarmonicKirillovExactPacket
import HilbertHarmonicBlockDisk
import HilbertHarmonicCanonicalLine
import HilbertHarmonicProductDisk
import HilbertHarmonicBlockSlice

/-! §30, 7040–7058. Canonical translated continuations for all residual patterns. -/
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

include hN in
theorem harmonic_canonical_patterns {Λ : Type}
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
    (full : ∀ n i, harmonicArchAdmission η (Q i) (H n) →
      Differentiable ℂ (G i) ∧ ∃ c d : P → ℂ, harmonicFullRay c d (G i) ∧
        ∀ w, harmonicNewRoots w (M w) (A w) (x w i) (c w) (d w)) :
    ∃ s₀ : ℕ → Finset ι,
      (∀ n i, i ∈ s₀ n ↔ harmonicArchAdmission η (Q i) (H n) ∧
        ∀ w, ((A w).label (x w i)).1 = l w) ∧
      (∀ n, (s₀ n).card ≤ Module.finrank ℂ
        (KLFixed η (harmonicArchSpace η (fun j => 2*H n j-1)) (wwLevelIdeal E (fun _ => 2)))) ∧
      (∀ n, ∃ T : PacketModel E mixedTraceChar (fun w _ => M w) (fun w _ => x w)
          (s₀ n) (fun _ => 0) ((fun (n : ℕ) (i : ι) (q : Places (mixedPrimeSet E) ((fun n => ∏ j, 2 * (H n j:ℝ)) n)) =>       2 * (harmonicClassAlpha (goodPlace q) (M (goodPlace q)) (A (goodPlace q))         (x (goodPlace q) i) : ℂ).re) n) η (fun _ => 2*(n+1)+1) (Lp ℂ 2 (traceVolume F₀ η)),
        T.ρ = traceRight F₀ η ∧ ∀ i u, T.vector i u ∈ Q i.val) ∧
    ∃ (tw : ι → ι) (χ : ℤˣ) (f : TraceQuotient ℚ → ℂ)
      (U : Lp ℂ 2 (traceVolume F₀ η) ≃ₗᵢ[ℂ] Lp ℂ 2 (traceVolume F₀ η)),
      Function.Involutive tw ∧ Function.Involutive U ∧
      (∀ i z, U z ∈ Q (tw i) ↔ z ∈ Q i) ∧
      (∀ z, ∀ᵐ y ∂traceVolume F₀ η, U z y = f y * z y) ∧
      (∀ y : (AdeleRing (𝓞 ℚ) ℚ)ˣ, f (leftProjection (diagonalPGL ℚ).range (mellinRepresentative y)) =
        (harmonicIdeleClass hD v (y:mellinClass ℚ)).val) ∧
      (∀ k i, (fun n i => harmonicArchAdmission η (Q i) (H n)) k i → (fun n i => harmonicArchAdmission η (Q i) (H n)) k (tw i)) ∧
      (∀ k i, (fun n i => harmonicArchAdmission η (Q i) (H n)) k i → ∀ w, x w (tw i) = t w (x w i)) ∧
      (χ:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p) ∧
    let Y := fun (_ : ℕ) i => G (tw i) (1/2)
    let lab := fun (_ : ℕ) i p => squarefreeUnit ((A (ι₀ p)).label (x (ι₀ p) i)).2
    let K := fun n => ∏ u, 2*(H n u:ℝ)
    let root := fun n : ℕ => patternRoot χ (n+1)
    let F := fun (n : ℕ) (i : ι) (z : ℂ) => G (tw i) (z - (((n+1:ℕ):ℂ)+1/2))
    (∀ n, ∀ i ∈ s₀ n, harmonicLineContinuation η N D M A x i (n+1) (F n i) ∧
      F n i ((n:ℂ)+2) = G (tw i) (1/2)) ∧
    (∀ ρ : ℕ → Finset ι, (∀ n, ρ n ⊆ s₀ n) → ∀ J : ℕ → ι → ℂ → ℂ,
      (∀ n, ∀ i ∈ ρ n, harmonicLineContinuation η N D M A x i (n+1) (J n i)) →
      (∀ n, ∀ i ∈ ρ n, J n i = F n i ∧
        (root n * ∏ p, lab n i p = -1 → J n i ((n:ℂ)+2) = 0)) ∧
      ∀ b h', harmonicFullEvent b h' ρ (fun n i => J n i ((n:ℂ)+2)) =
        harmonicFullEvent b h' ρ (fun _ i => G (tw i) (1/2))) ∧
    (∀ n, ∀ i ∈ s₀ n, harmonicComparedValue η N D M A x i (n+1) (Y n i) ∧
      (root n * ∏ p, lab n i p = -1 → Y n i = 0)) ∧
    ∀
    (_family : harmonicExactFamily N D Y₀ A x K s₀ Λ)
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
      1/4 ≤ liminf (fun j => ((harmonicFullEvent K h (patternRow s₀ lab e) Y (f j)).card : ℝ) /
        (patternRow s₀ lab e (f j)).card) atTop) ∧
    (1 < (∏ p ∈ S, p) →
    Tendsto (fun n => (((s₀ n).filter fun i => root n * ∏ p, lab n i p = 1).card:ℝ) /
      (s₀ n).card) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n => (((s₀ n).filter fun i => root n * ∏ p, lab n i p = -1).card:ℝ) /
      (s₀ n).card) atTop (𝓝 (1/2)) ∧
    1/8 ≤ liminf (fun n => ((harmonicFullEvent K h s₀ Y n).card : ℝ) / (s₀ n).card) atTop) := by
  have tensor (T : Finset P) (ht : E ⊆ T) k i a b :=
    harmonic_product_disk T η Y₀ x H A Q k i (products T ht k i a b)
  have slices := (harmonic_block_slices E η Y₀ x H A Q support tensor).1
  have build (T : Finset P) (ht : E ⊆ T) (k) :=
    (harmonic_block_disk_realization T η Y₀ x H A Q k spec.orth (tensor T ht k)).2
  have realize : ∀ T : Finset P, E ⊆ T → ∀ B, ∀ᶠ k in atTop,
      harmonicFiniteRealization T η Y₀ x H A Q B k :=
    fun T ht B => Eventually.of_forall (fun n => build T ht n B)
  have real₀ := fun n => build E (Subset.refl E) n (fun w _ => (M w).B)
  have exactPackets := harmonic_kirillov_exact_packet N D hN hD η Y₀ A t r data
    H H_eq x Q ξ s spec slices model bern dim real₀
  obtain ⟨s₀,original,cards,ready,tw,χ,f,U,ht,iu,mem,mul,tor,transport,classes,hχ,comp,rest⟩ :=
    harmonic_exact_patterns (Λ:=Λ) N D hN hD Y₀ A t r data V un ram H x H_eq η ν ρ₀ μ₀
      mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ η₁ m μ hm₁ hμ Q spec slices h hh ind principal
      model bern dim realize G full exactPackets
  refine ⟨s₀,original,cards,ready,tw,χ,f,U,ht,iu,mem,mul,tor,transport,classes,hχ,?_⟩
  intro Y lab K root F
  have localInputs := data
  choose χ₀ sq₀ sep₀ cont exh fell irr bls maps using localInputs
  have disk (k j) : harmonicDiskModel (η j) (2*H k j-1) := by
    rw [H_eq,show 2*(k+2)-1 = 2*(k+1)+1 by omega]
    exact model k j
  have admiss (w : E) (i) := harmonic_bernstein_transport w.val (M w.val) (bern w.val) i (irr _ i)
  obtain ⟨line,same⟩ := harmonic_canonical_line η N D hN hD Y₀ A x H H_eq Q spec s₀ original
    real₀ v exh fell irr ind principal admiss disk (fun n i a w => slices w i n a)
    χ hχ tw t classes V un ram transport G full
  refine ⟨fun n i hi => ⟨(line n i hi).1,(line n i hi).2.1⟩,?_,comp,rest⟩
  intro ρ sub J hJ
  refine ⟨?_,same ρ sub J hJ⟩
  intro n i hi
  obtain ⟨_,_,_,zero,unique⟩ := line n i (sub n hi)
  have eq := unique _ (hJ n i hi)
  exact ⟨eq,fun hneg => by rw [eq]; exact zero hneg⟩

end QuadraticTwists.Hilbert.Hecke
