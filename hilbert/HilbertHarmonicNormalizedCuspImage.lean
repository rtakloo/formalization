import HilbertHarmonicObservableImage
import HilbertHarmonicPacketModular
import HilbertHarmonicCuspSlash

/-! §22, 5090–5093 and §30, 7036–7039. Normalized cusp forms on the counted image. -/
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



local notation "U₀" => {z : ℂ // 0 < Complex.im z}
local notation "I∞" => comap Complex.im atTop

def harmonicUpperExtension (f : Forms) (z : ℂ) : ℂ :=
  if hz : 0 < z.im then f ⟨z,hz⟩ else 0

/-- Normalization uses the specified Fourier coefficients. The matrix entries
range over all integral representatives of all cusps, including infinity. -/
def harmonicNormalizedCusp (level weight : ℕ) (f : Forms) (coeff : ℕ → ℂ) : Prop :=
  DifferentiableOn ℂ (harmonicUpperExtension f) {z : ℂ | 0 < z.im} ∧
  coeff 1 = 1 ∧
  (∀ z : U₀, HasSum (fun m : ℕ => coeff (m+1) *
    Complex.exp (2*Real.pi*Complex.I*((m:ℂ)+1)*z.val)) (f z)) ∧
  ∀ a b c d : ℤ, a*d-b*c = 1 →
    let slash := fun z : ℂ =>
      harmonicUpperExtension f ((a*z+b)/(c*z+d)) / (c*z+d)^weight
    ((level:ℤ) ∣ c → ∀ z : U₀, ∃ hw : 0 < ((a*z.val+b)/(c*z.val+d)).im,
      f ⟨_,hw⟩ = (c*z.val+d)^weight * f z) ∧
    (∀ z : ℂ, 0 < z.im → slash (z+level) = slash z) ∧
    ZeroAtFilter I∞ slash

theorem harmonic_normalized_cusp_restrict (level weight : ℕ) (f : ℂ → ℂ) (coeff : ℕ → ℂ)
    (hol : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (one : coeff 1 = 1)
    (expand : ∀ z : U₀, HasSum (fun m : ℕ => coeff (m+1) *
      Complex.exp (2*Real.pi*Complex.I*((m:ℂ)+1)*z.val)) (f z.val))
    (act : ∀ a b c d : ℤ, a*d-b*c = 1 → (level:ℤ) ∣ c → ∀ z : U₀,
      f ((a*z.val+b)/(c*z.val+d)) = (c*z.val+d)^weight * f z.val)
    (cusp : ∀ a b c d : ℤ, a*d-b*c = 1 →
      let slash := fun z : ℂ => f ((a*z+b)/(c*z+d)) / (c*z+d)^weight
      (∀ z : ℂ, 0 < z.im → slash (z+level) = slash z) ∧ ZeroAtFilter I∞ slash) :
    harmonicNormalizedCusp level weight (fun z => f z.val) coeff := by
  have agree (z : ℂ) (hz : 0 < z.im) :
      harmonicUpperExtension (fun w => f w.val) z = f z := dif_pos hz
  refine ⟨hol.congr (fun z hz => agree z hz),one,expand,?_⟩
  intro a b c d det slash
  have pos (z : ℂ) (hz : 0 < z.im) : 0 < ((a*z+b)/(c*z+d)).im := by
    have hd : (a:ℝ)*d-b*c = 1 := by exact_mod_cast det
    simpa only [Complex.ofReal_intCast] using
      (harmonic_slash_factor (harmonicIntegralUnit ℝ a b c d det) a b c d rfl hd z hz).2.2.1
  have same (z : ℂ) (hz : 0 < z.im) :
      slash z = f ((a*z+b)/(c*z+d)) / (c*z+d)^weight := by
    unfold slash
    rw [agree _ (pos z hz)]
  obtain ⟨period,zero⟩ := cusp a b c d det
  refine ⟨fun hc z => ⟨pos z.val z.property,act a b c d det hc z⟩,?_,?_⟩
  · intro z hz
    rw [same _ (by simpa using hz),same z hz]
    exact period z hz
  exact Tendsto.congr' ((tendsto_comap (f:=Complex.im) (x:=atTop)).eventually
    (eventually_gt_atTop (0:ℝ)) |>.mono fun z hz => (same z hz).symm) zero

set_option maxRecDepth 5000
include hN in
theorem harmonic_normalized_cusp_image {Λ : Type}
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

  obtain ⟨s₀,original,tw,χ,ht,hχ,result⟩ :=
    harmonic_observable_image_patterns (Λ:=Λ) N D hN hD Y₀ A t r data V un ram H x H_eq η ν ρ₀ μ₀
      mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ η₁ m μ hm₁ hμ Q spec support h hh ind principal
      model bern dim products G input
  refine ⟨s₀,original,tw,χ,ht,hχ,?_⟩
  intro sep
  obtain ⟨forms,e,J,a,ε,obs,packet,rest⟩ := result sep
  refine ⟨forms,e,J,a,ε,?_⟩
  intro prime second
  refine ⟨?_,obs,packet,rest⟩
  intro n f hf
  obtain ⟨i,hi⟩ := (e n).surjective ⟨f,hf⟩
  rw [← show (e n i).val = f from congrArg Subtype.val hi]
  obtain ⟨T,u₁,hr,_,row⟩ := packet n
  obtain ⟨eq,_,_,first,form,coeff⟩ := row i
  rw [coeff,form]
  have bad (w) (hw : w ∈ E) : w.maximalIdeal.asIdeal ∈ mixedPrimeSet E := ⟨w,hw,rfl⟩
  have cond := ((original n i.val).mp i.property).2
  obtain ⟨hol,one,expand,law⟩ :=
    harmonic_packet_modular η N D Y₀ A x n i T hr bad (model n) cond (u₁ i) eq first
  have cusp := harmonic_packet_cusp_slash η N D Y₀ A x n i T hr bad (model n) cond
    (u₁ i) eq (Nat.pos_of_ne_zero hN.ne_zero)
  refine harmonic_normalized_cusp_restrict N (2*(n+2)) _ _ hol one expand ?_ cusp
  intro a₀ b c d det hc z
  obtain ⟨_,_,action⟩ := law a₀ b c d det hc z
  exact action

end QuadraticTwists.Hilbert.Hecke
