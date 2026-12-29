import HilbertHarmonicCanonicalPatternsArea
import HilbertAdjointSignedShort
import HilbertHarmonicLiftCharacter
import HilbertHarmonicClassLift

/-! §30, 7036–7046. Derive the adjoint ray on the entire twisted image
from the original Satake triples and the squarefree obstruction. -/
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
theorem harmonic_pattern_ray {Λ : Type}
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
      (∀ k i, harmonicArchAdmission η (Q i) (H k) → harmonicArchAdmission η (Q (tw i)) (H k)) ∧
      (∀ k i, harmonicArchAdmission η (Q i) (H k) → ∀ w, x w (tw i) = t w (x w i)) ∧
    ∃ χ : ℤˣ, (χ:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p) ∧
    ((∀ n (i j : s₀ n), (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) i.val) =
        harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) j.val)) → i = j) →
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
    (∀ᶠ k in atTop, ∀ i ∈ s₀ k, ∀ w ∈ E, harmonicTwistDetModel w
      (fun z => Polynomial.eval z (Matrix.diagonal (fun j => β (lift k i) (w,j))).charpoly.reverse)) →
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
  obtain ⟨s₀,original,tw,_,_,_,inv,_,_,_,_,admitTw,classes,_⟩ :=
    harmonic_all_classical_quarter (Λ:=Λ) N D hN hD Y₀ A t r data V un ram H x H_eq η ν ρ₀ μ₀
      mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ η₁ m μ hm₁ hμ Q spec slices h hh ind principal
      model bern dim tensor G input
  let dom := harmonicLevelDomain N hN
  have hs := harmonic_level_domain N hN
  obtain ⟨_,_,tiles,_,tests⟩ :=
    harmonic_area_tests N hN (1/2) 1 (by norm_num) harmonicModularDomain
      (harmonic_closed_domain harmonic_modular_cover) harmonic_modular_strip harmonic_transform_decay
  obtain ⟨s₁,other,χ,sign,result⟩ :=
    harmonic_rational_satake (Λ:=Λ) N D hN hD Y₀ A t r data V un ram H x H_eq η ν ρ₀ μ₀
      mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ η₁ m μ hm₁ hμ Q spec support h₀ hh₀ ind principal
      model bern dim products G input dom hs tiles (tests dom hs) adel mult
  have rows : s₁ = s₀ := funext fun n => Finset.ext fun i =>
    (other n i).trans (original n i).symm
  subst s₁
  refine ⟨s₀,original,tw,inv,admitTw,classes,χ,sign,?_⟩
  intro sep K P₀ count hit phase
  obtain ⟨unique,vanish,estimate⟩ := result sep dom hs
  refine ⟨unique,vanish,?_⟩
  intro root res total events ω sc classify lift cusp self β good ramakrishnan central cond full
    family familyLaw familySeries shift shiftPos euler completed C₂ pos tz R α pol models analytic normLaw
  choose χ₀ sq₀ sep₀ cont exh fell irr bls maps using data
  have cuspidal (k i) (hi : i ∈ s₀ k) : cusp (lift k i) := by
    by_contra hn
    obtain ⟨ψ,hc,ne,det,wit⟩ := self k i hi hn
    obtain ⟨b,hb,hb₁,rfl⟩ := classify ψ hc ne (harmonic_lift_quadratic _ _ ψ rfl det)
    have lev := ((original k i).mp hi).2
    exact harmonic_no_squarefree_twist N hN M A irr _ _ lev lev
      (harmonic_lift_ramified M _ _ Rat.infinitePlace hb hb₁ wit)
  let f := fun k i => full (lift k (tw i))
  have endpoints := harmonic_rational_endpoints E η Y₀ x H A Q ξ s η₁ m μ H_eq hm₁ hμ
    s₀ tw G pol f R (by
      filter_upwards [models,analytic,completed] with k hk ha hc
      intro i hi
      have rank := ha i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      have cj := cuspidal k j hj
      have fj : f k (tw j) = full (lift k j) := by simp only [f,inv j]
      have pj : pol k (tw j) = fun w z => Polynomial.eval z
          (Matrix.diagonal (fun a => β (lift k j) (w,a))).charpoly.reverse := by
        simp only [pol,inv j]
      have member := (familyLaw (cond (lift k j)) (lift k j)).mpr
        ⟨cj,(hc j hj cj).1,le_rfl⟩
      refine ⟨harmonic_twist_det_polynomials E (pol k (tw j)) (by rw [pj]; exact hk j hj),
        fj.symm ▸ (familySeries _ _ member).1,?_,rank⟩
      have signed (w : P) (hw : w ∉ E) : ‖(α k j w : ℂ)‖ = 1 ∧
          (α k (tw j) w = α k j w ∨ α k (tw j) w = -α k j w ∨
            α k (tw j) w = (α k j w)⁻¹ ∨ α k (tw j) w = -(α k j w)⁻¹) := by
        obtain ⟨had,lev⟩ := (original k j).mp hj
        unfold α
        rw [classes k j had w]
        have hd := harmonic_rat_away N D hN hD w hw
        exact harmonic_class_signed D hD w hd (M w) (A w) _ _ (V w _) (un w hd _)
          ((lev w).trans (harmonic_rat_outside N D hN hD w hw))
      have orig := harmonic_satake_det_ray E (α k j) (β (lift k j)) (full (lift k j))
        (pol k (tw j)) (fun w hw => (signed w hw).1) (good k j hj cj)
        (by rw [pj]; intros; rfl) (euler _ cj)
      obtain ⟨B,ray⟩ := (adjoint_signed_det_ray E _ _ _ _ signed orig).2
      refine ⟨max B 1,fun y hy => ?_⟩
      obtain ⟨hB,h1⟩ := max_lt_iff.mp hy
      rw [fj,ray y hB,adjointDetProduct]
      congr 2
      refine prod_congr rfl fun w _ => ?_
      have hn : 1-adjointPrimePower w y ≠ 0 := sub_ne_zero.mpr fun h =>
        (adjoint_prime_decay w y h1).2.ne (by rw [← h,norm_one])
      rw [harmonicScalarExtension,mul_div_cancel_left₀ _ hn]) normLaw
  refine estimate ω sc classify lift cusp self β good ramakrishnan central cond full
    family familyLaw familySeries shift shiftPos euler completed C₂ pos tz ?_
  intro τ _ compatible
  have images (k) := (harmonic_admitted_twist_image N Y₀ A t x
    (fun n i => harmonicArchAdmission η (Q i) (H n)) s₀ original tw inv admitTw classes sep
    τ k (compatible k)).2
  obtain ⟨indexed,first,last⟩ := endpoints
  refine ⟨fun k i => harmonicScalarExtension (pol k i),
    fun k i z => harmonicCompletedGerm ℚ z * harmonicRankinQuotient (R k i) (harmonicCompletedGerm ℚ) z,
    fun _ _ => 0,?_,?_,?_⟩
  · filter_upwards [indexed] with k hk
    rw [images]
    exact hk
  · filter_upwards [first] with k hk
    rw [images]
    exact hk
  filter_upwards [last] with cut hcut
  filter_upwards [hcut] with k hk
  rw [images]
  exact hk

end QuadraticTwists.Hilbert.Hecke
