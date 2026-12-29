import HilbertHarmonicAllSigns
import HilbertHarmonicAtkinCuspImage
import HilbertHarmonicJointTrace

/-! §30, 7022–7035 and §22, 5093–5094. Intrinsic labels on the full sign family. -/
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
section Packet
variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) ν)
local notation "R" => traceRight (finitePGLHaar ℚ) ν
variable (Nlev : ℕ) (D : ℤ) (hN : Squarefree Nlev) (hD : rationalFundamental D)
local notation "S" => patternPrimes Nlev D
local notation "B₀" => D.natAbs.primeFactors
local notation "E" => harmonicRatSupport Nlev D
variable (A : ∀ w : P, HarmonicKirillovData w)
local notation "M" => (fun w => harmonicKirillovPlace w (A w))
variable (J : ∀ w, MixedFamily w (harmonicKirillovPlace w (A w)))
variable (component : ∀ w, ι → (harmonicKirillovPlace w (A w)).D.Ω)
local notation "k" => (fun n : ℕ => fun _ : InfinitePlace ℚ => 2*(n+1)+1)
local notation "u₀" => (fun (i : ι) (v : E) => harmonicAxisNew M J (fun w => component w i) v)
local notation "u₂" => (fun (i : ι) (v : E) => (‖u₀ i v‖ : ℂ)⁻¹ • u₀ i v)

include hN hD in
theorem harmonic_packet_intrinsic_atkin
    (n : ℕ) {L₀ : Finset ι} (a : L₀)
    {B : Set (Ideal (𝓞 ℚ))} {K : ℝ} {r : Places B K → ℕ} {x : ι → Places B K → ℝ}
    (Q : PacketModel E mixedTraceChar (fun w _ => M w) (fun w _ => component w)
      L₀ r x ν (k n) H)
    (hr : Q.ρ = R) (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ B)
    (cond : ∀ w, ((J w).label (component w a.val)).1 = Nlev.factorization (harmonicRatNorm w))
    (v : harmonicFiniteSmooth ν (k n)) (eq : v.val = Q.vector a (u₂ a.val))
    :
    let F := harmonicUpperAxis (n+1) (harmonicRealization ν (k n) v)
    harmonicAtkinSigns Nlev n (fun z => F z.val / harmonicAxisPositive F 1)
      (fun p => squarefreeUnit ((J (harmonicRatPlace p)).label (component (harmonicRatPlace p) a.val)).2) := by
  intro axis₀
  intro p hp dv b d bez
  have ne : (!![(p:ℚ),b;Nlev,(p:ℚ)*d] : LocalMat ℚ).det ≠ 0 := by
    let m := Nlev/p
    have hm : p*m = Nlev := Nat.mul_div_cancel' dv
    have hbez : (p:ℚ)*d-(m:ℚ)*b = 1 := by exact_mod_cast bez
    have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    simp [Matrix.det_fin_two]
    rw [← hm,Nat.cast_mul]
    convert hp' using 2
    linear_combination (p:ℚ) * hbez
  let W : (LocalMat ℚ)ˣ := Matrix.GeneralLinearGroup.mkOfDetNeZero _ ne
  have trans := harmonic_packet_atkin ν Nlev D hN hD A J component n a Q hr bad cond
    v eq p hp dv b d bez W rfl
  have signs : (labelSign ((J (harmonicRatPlace p)).label (component (harmonicRatPlace p) a.val)).2 : ℂ) =
      (squarefreeUnit ((J (harmonicRatPlace p)).label (component (harmonicRatPlace p) a.val)).2 : ℂ) := by
    cases ((J (harmonicRatPlace p)).label (component (harmonicRatPlace p) a.val)).2 <;> norm_num [labelSign,squarefreeUnit]
  have law := harmonic_atkin_slash ν n Nlev p hp dv b d bez W rfl v
    (labelSign ((J (harmonicRatPlace p)).label (component (harmonicRatPlace p) a.val)).2 : ℂ) (fun y => (trans y).2)
  rw [signs] at law
  let F := harmonicUpperAxis (n+1) (harmonicRealization ν (fun _ => 2*(n+1)+1) v)
  exact harmonic_atkin_restrict Nlev n p dv b d (fun z => F z / harmonicAxisPositive F 1)
    (squarefreeUnit ((J (harmonicRatPlace p)).label (component (harmonicRatPlace p) a.val)).2 : ℂ) law


end Packet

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


def harmonicCoefficientSign (n : ℕ) (f : Forms) (p : ℕ) (σ : ℤˣ) : Prop :=
  ∃ b : ℕ → ℂ, b p = (p:ℂ)^(n+1)*(-(σ:ℂ)) ∧
    ∀ z, HasSum (fun m : ℕ => b (m+1) *
      Complex.exp (2*Real.pi*Complex.I*((m:ℂ)+1)*z.val)) (f z)

theorem harmonic_coefficient_sign {N n : ℕ} {f : Forms} {a u : ℕ → ℂ} {ε : ℕ → ℤˣ}
    (form : harmonicTraceEigenform N n f a u ε) (p : ℕ) (hp : p.Prime) (hd : p ∣ N)
    (σ : ℤˣ) : harmonicCoefficientSign n f p σ ↔ ε p = σ := by
  have expand := form.1.2.2.1
  have eq : a p = (p:ℂ)^(n+1)*(-(ε p:ℂ)) := by
    simpa only [harmonicPrimeClassical,if_pos hd,mul_one,form.2.1.1,
      if_neg hp.not_dvd_one,mul_zero,sub_zero] using form.2.1.2 p hp 1 one_pos
  constructor
  · rintro ⟨b,hb,expansion⟩
    have same := harmonic_packet_unique a b f expand expansion p hp.pos
    rw [eq,hb] at same
    have ne : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have e := neg_injective (mul_left_cancel₀ (pow_ne_zero _ ne) same)
    apply Units.ext
    exact_mod_cast e
  rintro rfl
  exact ⟨a,eq,expand⟩

set_option maxRecDepth 5000
include hN in
theorem harmonic_intrinsic_signs {Λ : Type} (dvd : (N:ℤ) ∣ D)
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
    (∀ n, ∀ f ∈ forms n, harmonicAtkinSigns N n f (ε n f)) ∧
    (∀ n, ∀ f ∈ forms n, ∃ i : s₀ n, (e n i).val = f ∧
      harmonicTraceEigenform N n f (a n f)
        (fun p => (harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) i.val):ℂ)) (ε n f)) ∧
    (∀ n (δ : ↥N.primeFactors → ℤˣ),
      (forms n).filter (fun f => ∀ p : ↥N.primeFactors, ε n f p.val = δ p) =
      (forms n).filter (fun f => ∀ p : ↥N.primeFactors, harmonicCoefficientSign n f p.val (δ p))) ∧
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

  obtain ⟨s₀,original,tw,ht,result⟩ :=
    harmonic_all_signs (Λ:=Λ) N D hN hD Y₀ dvd A t r data V un ram H x H_eq η ν ρ₀ μ₀
      mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ η₁ m μ hm₁ hμ Q spec support h hh ind principal
      model bern dim products G input
  refine ⟨s₀,original,tw,ht,?_⟩
  intro cut Y sep
  obtain ⟨forms,e,J,a,ε,cusp,obs,packet,rows,rest⟩ := result sep
  refine ⟨forms,e,J,a,ε,?_⟩
  intro prime second
  have act : ∀ n, ∀ f ∈ forms n, harmonicAtkinSigns N n f (ε n f) := by
    intro n f hf
    obtain ⟨i,hi⟩ := (e n).surjective ⟨f,hf⟩
    rw [← show (e n i).val = f from congrArg Subtype.val hi]
    obtain ⟨T,u₁,hr,_,row⟩ := packet n
    obtain ⟨eq,_,_,_,form,_⟩ := row i
    rw [(rows n i).2.1,form]
    have bad (w) (hw : w ∈ E) : w.maximalIdeal.asIdeal ∈ mixedPrimeSet E := ⟨w,hw,rfl⟩
    exact harmonic_packet_intrinsic_atkin η N D hN hD Y₀ A x n i T hr bad
      ((original n i.val).mp i.property).2 (u₁ i) eq
  have trace := harmonic_joint_trace_image N hN s₀ forms e a ε
    (fun i p => (harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) i):ℂ))
    (fun i p => squarefreeUnit ((A (W₀ p)).label (x (W₀ p) i)).2)
    act cusp (fun n i => ⟨(rows n i).2.1,(rows n i).2.2.1⟩)
  refine ⟨act,?_,?_,cusp,obs,packet,rows,rest⟩
  · intro n f hf
    obtain ⟨i,hi,_,form⟩ := trace n f hf
    exact ⟨i,hi,form⟩
  intro n δ
  apply filter_congr
  intro f hf
  obtain ⟨i,_,_,form⟩ := trace n f hf
  apply forall_congr'
  intro p
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp p.property
  exact (harmonic_coefficient_sign form p.val hp hd (δ p)).symm

end QuadraticTwists.Hilbert.Hecke
