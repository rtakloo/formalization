import HilbertHarmonicGlobalFamily

/-! §29, lines 6722–6739 and §22, lines 5057–5071.
Use the original adjoint data for both the lift and the twisted norm. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 200000

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar projMeas projBorel


attribute [local instance] localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace F
local notation "m₀" => finitePGLHaar F


section Original
variable (E : Finset (FinitePlace F))

def harmonicOriginalRay (a : P → ℂˣ) (D : P → ℂ → ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ B : ℝ, ∀ t : ℝ, B < t → f t =
    (∏' w : {w : P // w ∉ E}, adjointEulerFactor w.val (a w.val) t) *
    (∏ w ∈ E, D w (adjointPrimePower w t))⁻¹

omit [IsTotallyReal F] [Countable F] in
theorem harmonic_original_lift_ray (a : P → ℂˣ) (D : P → ℂ → ℂ) (f : ℂ → ℂ)
    (bad : harmonicAdjointPolynomials E D) (ray : harmonicOriginalRay E a D f) :
    adjointDetModels E (fun v z => harmonicScalarExtension D v (adjointPrimePower v z)) ∧
    adjointDetRay E a (harmonicScalarExtension D) f := by
  constructor
  · intro w hw
    obtain ⟨I,ρ,N,g,hi,back,nil,temp,det⟩ := harmonic_scalar_extension E D bad w hw
    exact ⟨I,ρ,N,g,hi,back,nil,temp,fun s => det _⟩
  obtain ⟨B,hB⟩ := ray
  refine ⟨max B 1,fun t ht => ?_⟩
  have hz : 1 < (t:ℂ).re := (max_lt_iff.mp ht).2
  have cancel : adjointDetProduct E (harmonicScalarExtension D) t =
      ∏ w ∈ E, D w (adjointPrimePower w t) := by
    refine prod_congr rfl fun w _ => ?_
    have hn : 1-adjointPrimePower w t ≠ 0 := sub_ne_zero.mpr fun h =>
      (adjoint_prime_decay w t hz).2.ne (by rw [← h,norm_one])
    exact mul_div_cancel_left₀ _ hn
  rw [cancel,hB t (max_lt_iff.mp ht).1]

omit [IsTotallyReal F] [Countable F] in
theorem harmonic_original_transport (n : InfinitePlace F → ℕ) (a b : P → ℂˣ)
    (D : P → ℂ → ℂ) (f : ℂ → ℂ)
    (signed : ∀ w ∉ E, ‖(a w:ℂ)‖ = 1 ∧
      (b w = a w ∨ b w = -a w ∨ b w = (a w)⁻¹ ∨ b w = -(a w)⁻¹))
    (bad : harmonicAdjointPolynomials E D) (hf : Differentiable ℂ f)
    (ray : harmonicOriginalRay E a D f) :
    harmonicOriginalRay E b D f ∧
    (∀ w ∉ E, ∀ z, adjointEulerFactor w (a w) z = adjointEulerFactor w (b w) z) ∧
    ∀ z : ℂ, 1 < z.re → harmonicTensorRankin E n a D z = harmonicTensorRankin E n b D z := by
  have h (w : P) (hw : w ∉ E) :=
    adjoint_signed_root_match (signed w hw).1 (signed w hw).2
  have eq (w : P) (hw : w ∉ E) (z : ℂ) :=
    adjoint_ray_factor_eq w z _ _ (signed w hw).1 (h w hw).1 (h w hw).2
  have tr : harmonicOriginalRay E b D f := by
    obtain ⟨B,hB⟩ := ray
    refine ⟨B,fun t ht => ?_⟩
    rw [hB t ht]
    congr 1
    exact tprod_congr fun w => eq w.val w.property t
  refine ⟨tr,eq,fun z hz => ?_⟩
  rw [harmonic_tensor_factor E n a (fun w hw => (signed w hw).1) D bad f hf ray z hz,
    harmonic_tensor_factor E n b (fun w hw => (h w hw).1) D bad f hf tr z hz]

omit [Countable F] [IsTotallyReal F] in
theorem harmonic_original_quotient (n : InfinitePlace F → ℕ) (a : P → ℂˣ)
    (unit : ∀ w ∉ E, ‖(a w : ℂ)‖ = 1) (D : P → ℂ → ℂ)
    (bad : harmonicAdjointPolynomials E D) (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (ray : harmonicOriginalRay E a D f)
    (Z R : ℂ → ℂ) (mz : MeromorphicAt Z 1) (pole : mz.order = ((-1:ℤ) : WithTop ℤ))
    (mr : MeromorphicAt R 1) (pr : mr.order = ((-1:ℤ) : WithTop ℤ))
    (zeta : ∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
      Z z = ttDeletedZeta (F:=F) ∅ z * Complex.Gammaℝ z ^ Fintype.card (InfinitePlace F))
    (tensor : ∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1, R z = harmonicTensorRankin E n a D z) :
    harmonicRankinQuotient R Z 1 = f 1 * adjointGammaFactor (fun v => n v + 1) 1 ∧
    f 1 ≠ 0 := by
  obtain ⟨hol,nz,eq⟩ := harmonic_quotient_regular R Z mr pr mz pole
  have path : Tendsto (fun t : ℝ => 1 + (t : ℂ)) (𝓝[>] 0) (𝓝[{z : ℂ | 1 < z.re}] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (show ContinuousAt (fun t : ℝ => 1 + (t : ℂ)) 0 by
        fun_prop).continuousWithinAt (s:=Set.Ioi 0) |>.tendsto
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    simp [ht]
  have sub : 𝓝[{z : ℂ | 1 < z.re}] 1 ≤ 𝓝[≠] (1 : ℂ) :=
    nhdsWithin_mono _ (fun z hz => show z ≠ 1 from fun e => by
      change 1 < z.re at hz
      simp [e] at hz)
  have g := (hf.continuous.continuousAt (x:=1)).mul (adjoint_arch_pole n).1
  have val : harmonicRankinQuotient R Z 1 = f 1 * adjointGammaFactor (fun v => n v + 1) 1 := by
    apply tendsto_nhds_unique (hol.continuousAt.continuousWithinAt.tendsto.comp path)
    apply (g.continuousWithinAt.tendsto.comp path).congr'
    have agree : ∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
        f z * adjointGammaFactor (fun v => n v + 1) z = harmonicRankinQuotient R Z z := by
      filter_upwards [eq.filter_mono sub,zeta,tensor,self_mem_nhdsWithin] with z he hz hr hs
      apply mul_right_cancel₀ he.1
      rw [he.2,hr,harmonic_tensor_factor E n a unit D bad f hf ray z hs,← hz,mul_comm]
    exact path.eventually agree
  exact ⟨val,(mul_ne_zero_iff.mp (val ▸ nz : f 1 * adjointGammaFactor (fun v => n v + 1) 1 ≠ 0)).1⟩

end Original

variable (E : Finset (FinitePlace F)) (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (Y₀ : ∀ w : FinitePlace F, HarmonicKirillovData w)
local notation "L" => (fun w => harmonicKirillovPlace w (Y₀ w))
variable (x : ∀ w, ι → (harmonicKirillovPlace w (Y₀ w)).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (D : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y₀ w)))
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
local notation "adm" => (fun k i => harmonicArchAdmission η (Q i) (H k))
local notation "n₀" => (fun k j => 2*H k j-1)
local notation "α₀" => (fun (_ : ℕ) i w => harmonicClassAlpha w (L w) (D w) (x w i))
local notation "a₁" => (fun i w => harmonicClassFirst w (L w) (D w) (x w i))
local notation "a₂" => (fun i w => harmonicClassSecond w (L w) (D w) (x w i))
local notation "Y" => AdeleRing (𝓞 F) F

set_option quotPrecheck false
local notation "q₀" => (fun w : FinitePlace F => Ideal.absNorm w.maximalIdeal.asIdeal)
local notation "Δ" => (NumberField.discr F : ℝ)
local notation "k₀" => (fun k j => 2 * H k j)

local notation "Xχ" => (mellinClass F →* ℂˣ)

theorem harmonic_original_adjoint
    (hh₀ : ∀ k j, 2 ≤ H k j)
    (hK : Tendsto (fun n => ∏ j, 2*(H n j:ℝ)) atTop atTop)
    (t : ∀ w, (L w).D.Ω → (L w).D.Ω)
    (r : P → ℕ) (hr : ∀ w ∉ E, r w = 0)
    (χ : mellinClass F →* ℂˣ) (hs : ∀ u, χ u ^ 2 = 1)
    (fc : ∀ y : Yˣ, adjointRayIdele r y → χ (y : mellinClass F) = 1)
    (V : ∀ v i, (L v).D.X i ≃ₗᵢ[ℂ] (L v).D.X (t v i))
    (inter : ∀ v a (m : InvertibleAt v) (y : Yˣ),
      (∀ j, 0 < (mellinRealUnit j y).val) → (mellinFiniteUnit v y).val = m.val.det →
      (∀ j : P, j ≠ v → mellinFiniteUnit j y = 1) →
      ∀ z, (L v).D.ρ (t v a) ((L v).H.e (projAt v m)) (V v a z) =
        (χ (y : mellinClass F)).val • V v a ((L v).D.ρ a ((L v).H.e (projAt v m)) z))
    (sep : ∀ v i b, ∀ T : (L v).D.X i ≃ₗᵢ[ℂ] (L v).D.X b,
      (∀ g z, (L v).D.ρ b g (T z) = T ((L v).D.ρ i g z)) → i = b)
    (exh : ∀ w, harmonicExhaustiveTemperedDual w (L w))
    (fell : ∀ w i, harmonicFell (L w).D i)
    (irr : ∀ w i, harmonicHilbertIrred (L w).D i)
    (bls : ∀ w i, ((D w).label (t w i)).1 ≤ max ((D w).label i).1 (2*r w))
    (N : Ideal (𝓞 F)) (hN : N ≠ 0) (support : ∀ w : P, w.maximalIdeal.asIdeal ∣ N → w ∈ E)
    (γ : P → Bool) (e : P → Option Bool) (d : P → Option ℕ)
    (compat : ∀ w ∈ E, ∃ a, ((D w).label a).1 = localExponent N w ∧
      harmonicPrescribe γ e d w ((D w).label (t w a)) ((D w).label a))
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) (ρ₀ : Measure ℝˣ)
    [∀ w, (ν w).IsHaarMeasure] [ρ₀.IsHaarMeasure]
    (μ₀ : Measure (AdeleRing (𝓞 F) F)ˣ) [μ₀.IsHaarMeasure]
    (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : μ₀ (mixedIdeleStd F) = (∏ _v : InfinitePlace F, ρ₀ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
    (hρ₀ : ρ₀ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (v : InfinitePlace F)
    (u : Set (AdeleRing (𝓞 F) F)ˣ) (hu₀ : IsAddFundamentalDomain (Additive Fˣ) u μ₀)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
    (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha₀ : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
    (η₁ : Measure (TraceGroup F)) [η₁.IsHaarMeasure]
    (m : InfinitePlace F → Measure ℝˣ) [∀ j, (m j).IsHaarMeasure]
    (μ : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
    (hm₁ : ∀ j, m j (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) =
      differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w)
    (spec : HarmonicSpectrum (traceRight m₀ η) (harmonicCuspSpace m₀ η ξ s) Q)
    (ram : ∀ k i, adm k i → {w | ((D w).label (x w i)).1 ≠ 0}.Finite)
    (prod : ∀ T : Finset P, E ⊆ T → ∀ k i, adm k i →
      (∀ w ∉ T, ((D w).label (x w i)).1 = 0) → harmonicProductDisk T η Y₀ x H D Q k i)
    (principal : ∀ w ∉ E, ∀ β : ℂˣ,
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) →
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ)⁻¹ →
      ∀ W : Submodule ℂ (LocalPGL (fieldAt w) → ℂ), W ≠ ⊥ →
      (∀ f ∈ W, harmonicSmoothInduced w β f) →
      (∀ g : LocalPGL (fieldAt w), ∀ f ∈ W, (fun x => f (x*g)) ∈ W) →
      ∀ f, harmonicSmoothInduced w β f → f ∈ W)
    (ind : ∀ w ∉ E, harmonicUnitaryInductionCriterion w (harmonicKirillovPlace w (Y₀ w)))
    (bern : ∀ w : P, harmonicBernsteinBound w)

    (dim : ∀ k, ∀ J : Ideal (𝓞 F), J ≠ 0 → FiniteDimensional ℂ
      (KLFixed η (harmonicArchSpace η (n₀ k)) J))
    (model : ∀ k j, harmonicDiskModel (η j) (n₀ k j))
    :
    let c := localExponent N
    let K := fun n => ∏ j, 2*(H n j:ℝ)
    let phase := fun k => (∏ j, (-1:ℝ)^(H k j)) * (∏ w ∈ E, labelSign (γ w))
    let positive := fun k => phase k = 1
    ∃ (ρ : ℕ → Finset ι) (tw : ι → ι) (f₀ : TraceQuotient F → ℂ)
      (U : Lp ℂ 2 (traceVolume m₀ η) ≃ₗᵢ[ℂ] Lp ℂ 2 (traceVolume m₀ η)),
      (∀ k i, i ∈ ρ k ↔ harmonicOriginal E c γ e d adm
        (fun w i => (D w).label (x w i)) (fun w i => (D w).label (t w (x w i))) k i) ∧
      Function.Involutive tw ∧ Function.Involutive U ∧ Continuous f₀ ∧
      (∀ i z, U z ∈ Q (tw i) ↔ z ∈ Q i) ∧
      (∀ z, ∀ᵐ y ∂traceVolume m₀ η, U z y = f₀ y * z y) ∧
      (∀ y : Yˣ, f₀ (leftProjection (diagonalPGL F).range (mellinRepresentative y)) =
        (χ (y : mellinClass F)).val) ∧
      (∀ k i, adm k i ↔ adm k (tw i)) ∧
      (∀ k i, adm k i → ∀ w, x w (tw i) = t w (x w i)) ∧
      (∀ k i, i ∈ ρ k ↔ harmonicSelected E c γ e d adm
        (fun w i => (D w).label (x w i)) (fun w i => (D w).label (t w (x w i))) k (tw i)) ∧
      (∀ k, ∀ i ∈ ρ k,
        let B := fun w => (D w).label (x w (tw i))
        0 < harmonicStandardConductor Δ q₀ B ∧
        harmonicStandardRoot (k₀ k) B = (phase k : ℂ) ∧
        ∀ G : ℂ → ℂ, harmonicStandardFE Δ q₀ (k₀ k) B G →
          phase k = -1 → G (1/2) = 0) ∧
      ∀ (G : ι → ℂ → ℂ),
      ∀ (K₀ : Xχ → Type) [∀ e, Field (K₀ e)] [∀ e, NumberField (K₀ e)]
        (T : ∀ e, Finset (FinitePlace (K₀ e))) (modulus : ∀ e, FinitePlace (K₀ e) → ℕ),
      (∀ e, ∀ w ∉ T e, modulus e w = 0) →
      ∃ X : Finset Xχ, 1 ∈ X ∧
      ∀ {Λ : Type}
    (_analytic : ∀ k i, adm k i →
      Differentiable ℂ (G i) ∧ ∃ c d, harmonicFullRay c d (G i) ∧
        ∀ w, harmonicNewRoots w (L w) (D w) (x w i) (c w) (d w))
    (level : P → ℝ) (cusp : Λ → Prop) (central : Λ → ℝ → ℂ) (cond : Λ → ℝ)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ) (A : ℝ) (_ha : 0 ≤ A)
    (_series : ∀ Q u, u ∈ family Q → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (_tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        A * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (_criterion : ∀ B u, u ∈ family B ↔ cusp u ∧
      (∀ t : ℝ, 0 < t → central u t = 1) ∧ cond u ≤ B)
    (pol : ℕ → ι → P → ℂ → ℂ) (f : ℕ → ι → ℂ → ℂ)
    (_classification : ∀ᶠ j in atTop, ∃ (bad : Finset ι) (lift : ι → Λ),
      harmonicRayRow E K₀ modulus X (ρ j) bad lift ∧
      let k := k₀ j
      (∀ i ∈ ρ j, i ∈ bad → Differentiable ℂ (f j i)) ∧
      (∀ i ∈ ρ j \ bad, let u := lift i
        cusp u ∧ (∀ y : ℝ, 0 < y → central u y = 1) ∧
        f j i = full u ∧
        ∃ (T : Finset P) (A : P → ℝ) (param : InfinitePlace F → Fin 3 → ℝ) (ε : ℂ) (bound b : ℝ),
        let N := ((Int.natAbs (NumberField.discr F):ℝ)^3) * adjointFiniteCost T A
        E ⊆ T ∧ (∀ w ∈ T, adjointWDRealization (A w) (if w ∈ E then level w else 0)) ∧
        (∀ v, param v = ![1,(k v:ℝ)-1,(k v:ℝ)]) ∧
        cond u = N * (∏ v, ∏ j, (3 + |param v j|)) ∧ ‖ε‖ = 1 ∧ 0 ≤ b ∧
        (∀ z : ℂ, -1 < z.re → z.re < 2 → ‖full u z‖ ≤ bound * Real.exp (b * ‖z‖^2)) ∧
        ∀ z : ℂ, z.re = -1 → z ≠ -1 →
          (N:ℂ)^(z/2) * adjointGammaFactor k z * full u z =
            ε * ((N:ℂ)^((1-z)/2) * adjointGammaFactor k (1-z) * full u (1-z))))
    (Z : ℂ → ℂ) (mz : MeromorphicAt Z 1) (_pole : mz.order = ((-1:ℤ) : WithTop ℤ))
    (_zeta : ∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
      Z z = ttDeletedZeta (F:=F) ∅ z * Complex.Gammaℝ z ^ Fintype.card (InfinitePlace F))
    (R : ℕ → ι → ℂ → ℂ)
    (_rows : ∀ᶠ k in atTop, ∀ i ∈ ρ k,
      harmonicAdjointPolynomials E (pol k i) ∧
      harmonicOriginalRay E (α₀ k i) (pol k i) (f k i) ∧
      (∃ mr : MeromorphicAt (R k i) 1, mr.order = ((-1:ℤ) : WithTop ℤ)) ∧
      (∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
        R k i z = harmonicTensorRankin E (n₀ k) (α₀ k i) (pol k i) z)),
    (∀ᶠ k in atTop, ∀ i ∈ ρ k,
      harmonicGlobalMV η ξ s H α₀ η₁ (fun _ => Q) m μ k (tw i)
        (harmonicFullLocal E α₀ k i (pol k i)) (f k i 1 * adjointGammaFactor (fun v => 2*H k v-1+1) 1)) →
    let Z := fun (_ : ℕ) i => G (tw i) (1/2)
    (∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ᶠ n in atTop, positive n →
      lo * K n ≤ ((ρ n).card : ℝ) ∧ ((ρ n).card : ℝ) ≤ hi * K n) ∧
    (∀ h₀ : ℝ → ℝ, Tendsto h₀ atTop atTop →
      harmonicEligibleDensity positive (1/4) ρ (harmonicFullEvent K (h₀ ∘ K) ρ Z)) ∧
    ∀ ε : ℝ, 0 < ε → harmonicLogDensity positive (1/4) ρ Z K ε := by
  intro c K phase positive
  have out (w : P) (hw : w ∉ E) : c w = 0 := by
    by_contra h
    exact hw (support w ((Associates.count_ne_zero_iff_dvd hN w.maximalIdeal.irreducible).mp h))
  obtain ⟨ρ,tw,f₀,U,original,ht,iu,cont,mem,mul,diag,hw,classes,selected,negative,est⟩ :=
    harmonic_global_family E η Y₀ x H D Q hh₀ hK t r hr χ hs fc V inter sep exh fell irr bls
      N hN support γ e d compat ν ρ₀ μ₀ mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ η₁ m μ hm₁ hμ spec ram
      prod principal ind bern dim model
  refine ⟨ρ,tw,f₀,U,original,ht,iu,cont,mem,mul,diag,hw,classes,selected,negative,?_⟩
  intro G K₀ fld nf T modulus supp
  obtain ⟨X,one,finish⟩ := est G K₀ T modulus supp
  have signed := harmonic_original_signed E η Y₀ x H D Q t r hr χ hs fc V inter c γ e d out
    ρ tw original classes
  refine ⟨X,one,?_⟩
  intro Λ analytic level cusp central cond family full A ha series tz criterion pol f classification
    Z mz pole zeta R rows globalLaw
  have entire : ∀ᶠ k in atTop, ∀ i ∈ ρ k, Differentiable ℂ (f k i) := by
    filter_upwards [classification] with k hk
    obtain ⟨bad,lift,_,dihedral,regular⟩ := hk
    intro i hi
    by_cases hb : i ∈ bad
    · exact dihedral i hi hb
    obtain ⟨cus,cen,eq,_⟩ := regular i (mem_sdiff.mpr ⟨hi,hb⟩)
    rw [eq]
    exact (series (cond (lift i)) (lift i)
      ((criterion _ _).mpr ⟨cus,cen,le_rfl⟩)).1
  refine finish (Λ:=Λ) analytic level cusp central cond family full A ha series tz criterion
    ?_ Z mz pole zeta (fun k i => pol k (tw i)) (fun k i => f k (tw i))
    (fun k i => R k (tw i)) ?_ ?_
  · filter_upwards [classification,rows] with k hk hr'
    obtain ⟨bad,lift,ray,_,regular⟩ := hk
    refine ⟨bad,lift,fun i => harmonicScalarExtension (pol k i),ray,?_⟩
    intro _ _ i hi
    obtain ⟨cus,cen,eq,wd⟩ := regular i hi
    obtain ⟨model',euler,_⟩ := hr' i (mem_sdiff.mp hi).1
    obtain ⟨models,detRay⟩ := harmonic_original_lift_ray E (α₀ k i) (pol k i) (f k i) model' euler
    rw [eq] at detRay
    exact ⟨cus,cen,models,detRay,wd⟩
  · filter_upwards [rows,entire] with k hk he
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨bad,ray,mer,tensor⟩ := hk j hj
    obtain ⟨tr,_,eq⟩ := harmonic_original_transport E (n₀ k) (α₀ k j) (α₀ k (tw j))
      (pol k j) (f k j) (signed k j hj) bad (he j hj) ray
    simp only [ht j]
    refine ⟨bad,he j hj,tr,mer,?_⟩
    filter_upwards [tensor,self_mem_nhdsWithin] with z hz hz'
    exact hz.trans (eq z hz')
  · filter_upwards [rows,entire,globalLaw] with k hk he hg
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨bad,ray,⟨mr,pr⟩,tensor⟩ := hk j hj
    obtain ⟨_,eq,_⟩ := harmonic_original_transport E (n₀ k) (α₀ k j) (α₀ k (tw j))
      (pol k j) (f k j) (signed k j hj) bad (he j hj) ray
    have loc : harmonicFullLocal E α₀ k (tw j) (pol k j) =
        harmonicFullLocal E α₀ k j (pol k j) := by
      funext w
      by_cases hw : w ∈ E
      · simp only [harmonicFullLocal,if_pos hw]
      simp only [harmonicFullLocal,if_neg hw,eq w hw 1]
    have value := (harmonic_original_quotient E (n₀ k) (α₀ k j)
      (fun w hw => (signed k j hj w hw).1) (pol k j) bad (f k j) (he j hj) ray
      Z (R k j) mz pole mr pr zeta tensor).1
    simp only [ht j,loc,value]
    exact hg j hj

end QuadraticTwists.Hilbert.Hecke
