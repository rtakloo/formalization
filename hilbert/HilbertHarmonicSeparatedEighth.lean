import HilbertHarmonicCanonicalMultiplicity
import HilbertHarmonicJointEighth
import HilbertHarmonicJointTrace
import HilbertHarmonicTranslateConverse

/-! §30, 7036–7046. From the newspace trace relation and Atkin operators
to normalized coefficient matching for an arbitrary fundamental discriminant. -/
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


def harmonicLevelTraceKernel (N n : ℕ) (f : Forms) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ N → ∀ b d : ℤ, (p:ℤ)*d-((N/p:ℕ):ℤ)*b = 1 →
    ∀ z : ℂ, 0 < z.im →
      harmonicPrimeTrace p (N/p) (n+1) b d (harmonicUpperExtension f) z = 0

open Complex Function.Periodic in
include hN in
theorem harmonic_bad_prime_expansion {n : ℕ} {f : Forms} {b : ℕ → ℂ} {ε : ℕ → ℤˣ}
    (new : harmonicNormalizedCusp N (2*(n+2)) f b)
    (trace : harmonicLevelTraceKernel N n f) (sign : harmonicAtkinSigns N n f ε)
    (p : ℕ) (hp : p.Prime) (dv : p ∣ N) (m : ℕ) (hm : 0 < m) :
    b (p*m) = (p:ℂ)^(n+1) * (-(ε p:ℂ)) * b m := by
  obtain ⟨r,d,bez,_⟩ := harmonic_atkin_matrix N p hN hp dv
  have sq : (ε p:ℂ)^2 = 1 := by
    rcases Int.units_eq_one_or (ε p) with h|h <;> rw [h] <;> norm_num
  let g := harmonicUpperExtension f
  have ext : ∀ z : {z : ℂ // 0 < z.im}, g z.val = f z := fun z => dif_pos z.property
  have law := harmonic_trace_recovers_u p (N/p) (n+1) hp r d g (ε p:ℂ) sq
    (fun z hz => (sign p hp dv r d bez z hz).2) (trace p hp dv r d bez)
  have series := new.2.2.1
  let a := fun n => if n = 0 then (0:ℂ) else b n
  have h0 : a 0 = 0 := by simp [a]
  have hs : ∀ z : ℂ, 0 < z.im → HasSum (fun n => a n * qParam 1 z ^ n) (g z) := by
    intro z hz
    let u := fun m : ℕ => a m * qParam 1 z ^ m
    have tail : HasSum (fun m => u (m+1)) (g z) := by
      rw [show g z = f ⟨z,hz⟩ from ext ⟨z,hz⟩]
      convert series ⟨z,hz⟩ using 1
      funext m
      simp only [u,a,Nat.succ_ne_zero,if_false]
      unfold qParam
      rw [← exp_nat_mul]
      congr 2
      push_cast
      ring
    rw [hasSum_nat_add_iff] at tail
    simpa only [u,Finset.sum_range_one,h0,zero_mul,add_zero,zero_add] using tail
  have eq := (harmonic_translate_converse g a h0 hs p hp.pos _ _).mp law m hm
  rw [mul_comm ((p:ℂ)^(n+1))]
  simpa only [zero_mul,add_zero,a,if_neg hm.ne',if_neg (Nat.mul_pos hp.pos hm).ne'] using eq

include hN in
theorem harmonic_separated_eighth {Λ : Type}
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
    let eig := fun i p => (harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) i):ℂ)
    let signs := fun i p => squarefreeUnit ((A (W₀ p)).label (x (W₀ p) i)).2
    ∀ (_trace : ∀ n f b, harmonicClassicalNew N n (U n) f b → harmonicLevelTraceKernel N n f)
    (_adel : ∀ n f b, harmonicClassicalNew N n (U n) f b →
      ∃ i, harmonicArchAdmission η (Q i) (fun _ => n+2) ∧
        (∀ w, ((A w).label (x w i)).1 = l w) ∧
        (∀ p : ℕ, p.Prime → ¬ p ∣ N →
          b p = (p:ℂ)^(n+1) * (Real.sqrt p:ℂ) * eig i p) ∧
        harmonicAtkinSigns N n f (signs i))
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
        total n (fun _ => True)) atTop) := by

  intro U eig signs trace adel spherical strong h
  have separate (n i j) (hi : harmonicArchAdmission η (Q i) (H n))
      (hj : harmonicArchAdmission η (Q j) (H n))
      (li : ∀ w, ((A w).label (x w i)).1 = l w)
      (lj : ∀ w, ((A w).label (x w j)).1 = l w)
      (eq : ∀ᶠ p : ℕ in cofinite, p.Prime → ¬ p ∣ N → eig i p = eig j p) : i = j := by
    apply strong n i j hi hj
    have tend : Tendsto harmonicRatNorm cofinite cofinite :=
      (Function.LeftInverse.injective harmonic_rat_inverse).tendsto_cofinite
    have away : ∀ᶠ p : ℕ in cofinite, p ∉ N.primeFactors := eventually_cofinite.mpr
      (N.primeFactors.finite_toSet.subset fun _ hw => not_not.mp hw)
    filter_upwards [tend.eventually eq,tend.eventually away] with w he hw
    have hp := harmonic_rat_prime w
    have hn : ¬ harmonicRatNorm w ∣ N := fun hd =>
      hw (Nat.mem_primeFactors.mpr ⟨hp,hd,hN.ne_zero⟩)
    have h₁ := (li w).trans (Nat.factorization_eq_zero_of_not_dvd hn)
    have h₂ := (lj w).trans (Nat.factorization_eq_zero_of_not_dvd hn)
    refine ⟨h₁,h₂,?_⟩
    let value := fun i v => (harmonicEigen v (M v) (A v) (x v i) : ℂ)
    have same : value i w = value j w :=
      (congrArg (value i) (harmonic_rat_inverse w)).symm.trans
        ((he hp hn).trans (congrArg (value j) (harmonic_rat_inverse w)))
    have a := harmonic_class_coordinate w (M w) (A w) (x w i)
      (harmonic_class_roots w (M w) (A w) (x w i)) h₁
    have b := harmonic_class_coordinate w (M w) (A w) (x w j)
      (harmonic_class_roots w (M w) (A w) (x w j)) h₂
    obtain ⟨T,ht⟩ := spherical w _ _ h₁ h₂
      (harmonic_reciprocal_trace _ _ (a.2.2.2.trans (same.trans b.2.2.2.symm)))
    obtain ⟨_,_,sep,_⟩ := data w
    exact sep _ _ T ht
  have mult (n f g b c) (hf : harmonicClassicalNew N n (U n) f b)
      (hg : harmonicClassicalNew N n (U n) g c)
      (eq : ∀ᶠ p : ℕ in cofinite, p.Prime → ¬ p ∣ N → b p = c p) : f = g := by
    obtain ⟨i,hi,li,gi,bi⟩ := adel n f b hf
    obtain ⟨j,hj,lj,gj,bj⟩ := adel n g c hg
    have weight : H n = fun _ => n+2 := funext (H_eq n)
    have ij := separate n i j (weight.symm ▸ hi) (weight.symm ▸ hj) li lj (by
      filter_upwards [eq] with p he
      intro hp hn
      have e := he hp hn
      rw [gi p hp hn,gj p hp hn] at e
      have pos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
      exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr pos).ne')) e)
    subst j
    have badf := harmonic_bad_prime_expansion N hN hf.2.1 (trace n f b hf) bi
    have badg := harmonic_bad_prime_expansion N hN hg.2.1 (trace n g c hg) bj
    exact harmonic_normalized_row_equal hf.2.1 hg.2.1
      (harmonic_prime_matching_row N hf gi badf) (harmonic_prime_matching_row N hg gj badg)
  obtain ⟨s₀,original,tw,inv,admitTw,classes,χ,sign,result⟩ :=
    harmonic_joint_eighth (Λ:=Λ) N D hN hD Y₀ A t r data V un ram H x H_eq η ν ρ₀ μ₀
      mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ η₁ m μ hm₁ hμ Q spec support h₀ hh₀ ind principal
      model bern dim products G input (by
        intro n f b hf
        obtain ⟨i,hi,li,good,_⟩ := adel n f b hf
        exact ⟨i,hi,li,Eventually.of_forall good⟩) mult
  refine ⟨s₀,original,tw,inv,admitTw,classes,χ,sign,result ?_⟩
  intro n i j he
  obtain ⟨hi,li⟩ := (original n i).mp i.property
  obtain ⟨hj,lj⟩ := (original n j).mp j.property
  exact Subtype.ext (separate n i j hi hj li lj
    (Eventually.of_forall fun p hp hn => congrArg Complex.ofReal (he p hp hn)))


end QuadraticTwists.Hilbert.Hecke
