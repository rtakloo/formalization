import HilbertHarmonicCanonicalPatternsArea
import HilbertHarmonicDivisibleQuarter
import HilbertHarmonicFamilyUnion
import HilbertHarmonicCompatibleQuarter

/-! §22, 5090–5097. Reassemble the canonical classical sign fibers at divisible level. -/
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

def harmonicCanonicalCell {J : Type} (forms : ℕ → Finset Forms)
    (label : ℕ → Forms → J) (d : J) (k : ℕ) :=
  (forms k).filter fun f => label k f = d

theorem harmonic_classical_partition {J : Type} [Fintype J] [Nonempty J]
    (forms : ℕ → Finset Forms) (label : ℕ → Forms → J)
    (K h : ℕ → ℝ) (Z : ℕ → Forms → ℂ) (g : ℕ → ℕ)
    (hp : ∀ n, 0 < K n) :
    let row := harmonicCanonicalCell forms label
    (∀ d, ∀ φ : ℕ → ℕ, StrictMono φ →
      (∃ lo : ℝ, 0 < lo ∧ ∀ᶠ n in atTop, lo * K (g (φ n)) ≤ ((row d (g (φ n))).card:ℝ)) ∧
      1/4 ≤ liminf (fun n => ((harmonicFullEvent K h (row d) Z (g (φ n))).card:ℝ) /
        (row d (g (φ n))).card) atTop) →
    1/4 ≤ liminf (fun n => ((harmonicFullEvent K h forms Z (g n)).card:ℝ) /
      (forms (g n)).card) atTop := by
  intro row estimate
  let cells := fun d n => row d (g n)
  have dis (n) (d : J) (_ : d ∈ (univ : Finset J)) (e : J) (_ : e ∈ (univ : Finset J))
      (ne : d ≠ e) : Disjoint (cells d n) (cells e n) := by
    apply disjoint_left.mpr
    intro f hf he
    exact ne ((mem_filter.mp hf).2.symm.trans (mem_filter.mp he).2)
  have total : (fun n => univ.biUnion fun d => cells d n) = forms ∘ g := by
    funext n
    ext f
    simp [cells,row,harmonicCanonicalCell]
  have bound := (harmonic_union_quarter (K ∘ g) (h ∘ g) (Z ∘ g) (fun _ => univ) cells dis
    (q:=1/4) (fun d φ hφ _ => (estimate d φ hφ).2)).2
  rw [total] at bound
  apply bound
  let d := Classical.arbitrary J
  obtain ⟨lo,hlo,low⟩ := (estimate d id strictMono_id).1
  filter_upwards [low] with n hn
  have pos : 0 < ((row d (g n)).card:ℝ) := (mul_pos hlo (hp _)).trans_le hn
  exact (Finset.card_pos.mp (show 0 < (row d (g n)).card by exact_mod_cast pos)).mono
    (filter_subset _ _)

include hN in
theorem harmonic_canonical_quarter {Λ : Type} (dvd : (N:ℤ) ∣ D)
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
    (f R : ℕ → ι → ℂ → ℂ),
    let α := fun (_ : ℕ) i w => harmonicClassAlpha w (M w) (A w) (x w i)
    let pol := fun k i w z => Polynomial.eval z
      (Matrix.diagonal (fun j => β (lift k (tw i)) (w,j))).charpoly.reverse
    (∀ᶠ k in atTop, ∀ i ∈ s₀ k, ∀ w ∈ E, harmonicTwistDetModel w
      (fun z => Polynomial.eval z (Matrix.diagonal (fun j => β (lift k i) (w,j))).charpoly.reverse)) →
    (∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image tw,
      Differentiable ℂ (f k i) ∧
      (∃ B : ℝ, ∀ y : ℝ, B < y → f k i y =
        (∏' w : {w : P // w ∉ E}, adjointEulerFactor w.val (α k i w.val) y) *
        (∏ w ∈ E, pol k i w (adjointPrimePower w y))⁻¹) ∧
      (∃ mr : MeromorphicAt (R k i) 1, mr.order = ((-1:ℤ) : WithTop ℤ)) ∧
      (∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
        R k i z = harmonicTensorRankin E (fun j => 2*H k j-1) (α k i) (pol k i) z)) →
    (∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image tw,
      harmonicSingleMV E η ξ s H α η₁ Q k i (pol k i) (R k i)
        (fun w => harmonicShellReference w (μ w))) →
    ∀ g : ℕ → ℕ, StrictMono g → (∀ᶠ j in atTop, 0 < (-1:ℤ)^(g j+2)*D) →
      (∀ δ, ∀ᶠ j in atTop, phase δ (g j)) ∧
      (1/4 ≤ liminf (fun j => (events (g j) (fun _ => True):ℝ) /
        total (g j) (fun _ => True)) atTop) ∧
      ∀ δ, (∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ᶠ j in atTop,
        lo * K (g j) ≤ (count δ (g j) : ℝ) ∧ (count δ (g j) : ℝ) ≤ hi * K (g j)) ∧
        1/4 ≤ liminf (fun j => (hit δ (g j):ℝ) / count δ (g j)) atTop) := by
  intro U eig adel mult h
  obtain ⟨s₀,original,tw,inv,admitTw,classes,χ,sign,result⟩ :=
    harmonic_canonical_patterns_area (Λ:=Λ) N D hN hD Y₀ A t r data V un ram H x H_eq η ν ρ₀ μ₀
      mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ η₁ m μ hm₁ hμ Q spec support h₀ hh₀ ind principal
      model bern dim products G input adel mult
  refine ⟨s₀,original,tw,inv,admitTw,classes,χ,sign,?_⟩
  intro sep K P₀ count hit phase
  obtain ⟨unique,vanish,estimate⟩ := result sep
  refine ⟨unique,vanish,?_⟩
  intro res total events ω sc classify lift cusp self β good ramakrishnan central cond full
    family familyLaw familySeries shift shiftPos euler completed C₂ pos tz f R α pol models analytic normLaw
    g hg positive
  have eligible (δ) : ∀ᶠ j in atTop, phase δ (g j) := by
    filter_upwards [positive] with j hj
    have eq := (harmonic_divisible_phase N D hD dvd χ sign (res δ) (g j)).mpr hj
    have e := congrArg Units.val eq
    rw [patternRoot,Units.val_mul,Units.val_mul,sign] at e
    simpa only [phase,res,Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one,mul_assoc] using e
  have fixed := (estimate ω sc classify lift cusp self β good ramakrishnan central cond full
    family familyLaw familySeries shift shiftPos euler completed C₂ pos tz f R models analytic normLaw).1
  refine ⟨eligible,?_,fun δ => fixed δ g hg (eligible δ)⟩
  have hh : Tendsto h atTop atTop := by
    apply hh₀.comp
    refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  let dom := harmonicLevelDomain N hN
  have hs := harmonic_level_domain N hN
  obtain ⟨eff,_,tiles,_,tests⟩ :=
    harmonic_area_tests N hN (1/2) 1 (by norm_num) harmonicModularDomain
      (harmonic_closed_domain harmonic_modular_cover) harmonic_modular_strip harmonic_transform_decay
  obtain ⟨_,s₁,original₁,_,_,_,_,result⟩ :=
    harmonic_trace_cusp_image (Λ:=Unit) N D hN hD Y₀ A t r data V un ram H x H_eq η ν ρ₀ μ₀
      mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ η₁ m μ hm₁ hμ Q spec support h hh ind principal
      model bern dim products G input
  have equal : s₁ = s₀ := funext fun k => Finset.ext fun i =>
    (original₁ k i).trans (original k i).symm
  subst s₁
  obtain ⟨forms,e,J,a,ε,_,trace,ent,act,cusp,_,_,series,_⟩ := result sep
  have fam (n) : harmonicClassicalFamily N n D (U n) (forms n) (a n) (J n) (ε n) := by
    have row := original n
    rw [show H n = fun _ => n+2 from funext (H_eq n)] at row
    refine (harmonic_petersson_coverage Y₀ A x Γ vol N n D hN eff dom hs tiles
      η Q (s₀ n) row (forms n) (e n) (a n) (J n) (ε n) ?_
      (fun f hf => tests dom hs n f _ (cusp n f hf)) (fun i => ent n _ (e n i).property)
      (fun i => (series n i).2.2.2.2.2) (adel n) (mult n) dom hs).1
    intro f hf
    obtain ⟨i,hi⟩ := (e n).surjective ⟨f,hf⟩
    have eq : (e n i).val = f := congrArg Subtype.val hi
    exact ⟨i,eq,eq ▸ (trace n i).1⟩
  let Z := fun n j => J n j ((n:ℂ)+2)
  let label := fun n f (p : ↥N.primeFactors) => ε n f p.val
  let subsetRow := fun (P₁ : (↥N.primeFactors → ℤˣ) → Prop) k => (forms k).filter fun f => P₁ (label k f)
  have card (P₁ : (↥N.primeFactors → ℤˣ) → Prop) (n : ℕ) :
      let row := subsetRow P₁
      (harmonicSignedClassical N n (U n) P₁).ncard = (row n).card ∧
      (harmonicClassicalEvent N n D (h n) (U n) P₁).ncard = (harmonicFullEvent K h row Z n).card := by
    intro row
    obtain ⟨hc,he⟩ := harmonic_intrinsic_counts hN U forms ε J h (fun n => (fam n).1) act
      (fun n f hf => ⟨a n f,cusp n f hf,((fam n).2 f hf).2.1⟩) P₁ n
    rw [hc,he,Set.ncard_coe_Finset,Set.ncard_coe_Finset]
    exact ⟨rfl,rfl⟩
  have all (n) : total n (fun _ => True) = (forms n).card ∧
      events n (fun _ => True) = (harmonicFullEvent K h forms Z n).card := by
    simpa [total,events,subsetRow] using card (fun _ => True) n
  simp_rw [fun n => (all n).1,fun n => (all n).2]
  refine harmonic_classical_partition forms label K h Z g (fun n => by unfold K; positivity) ?_
  let row := harmonicCanonicalCell forms label
  intro δ φ hφ
  have align : subsetRow (P₀ δ) = row δ := by
    funext k
    ext f
    simp only [subsetRow,row,harmonicCanonicalCell,mem_filter,P₀,funext_iff]
  have ids (n) := card (P₀ δ) n
  have eq (n) : count δ n = (row δ n).card ∧ hit δ n = (harmonicFullEvent K h (row δ) Z n).card := by
    rw [← align]
    exact ids n
  obtain ⟨⟨lo,_,hl,_,low⟩,lim⟩ := fixed δ (g ∘ φ) (hg.comp hφ) (hφ.tendsto_atTop.eventually (eligible δ))
  change 1/4 ≤ liminf (fun n => (hit δ (g (φ n)):ℝ) / count δ (g (φ n))) atTop at lim
  simp_rw [fun n => (eq n).1,fun n => (eq n).2] at lim
  refine ⟨⟨lo,hl,?_⟩,lim⟩
  filter_upwards [low] with n hn
  rw [← (eq (g (φ n))).1]
  exact hn.1

end QuadraticTwists.Hilbert.Hecke
