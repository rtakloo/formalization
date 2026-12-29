import HilbertHarmonicFamilyCompletion
import HilbertHarmonicGlobalMV

/-! §22, 5057–5071 and §29, 6722–6735. Combine the tensor Euler
product and one global norm law on the actual twisted family. -/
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

section Tensor
variable (E : Finset (FinitePlace F))
local notation "V" => InfinitePlace F

def harmonicTensorRankin (n : V → ℕ) (α : P → ℂˣ) (D : P → ℂ → ℂ) (z : ℂ) : ℂ :=
  let a := fun w => ![α w,(α w)⁻¹]
  (∏' w : P, if w ∈ E then (harmonicScalarExtension D w (adjointPrimePower w z))⁻¹ else
      ∏ u : Fin 2, ∏ v : Fin 2, (1-((a w u:ℂ)/(a w v:ℂ))*adjointPrimePower w z)⁻¹) *
    ∏ v : V, Complex.Gammaℂ z * Complex.Gammaℂ (z + (n v:ℂ))

omit [Countable F] [IsTotallyReal F] in
theorem harmonic_tensor_factor (n : V → ℕ) (α : P → ℂˣ)
    (unit : ∀ w ∉ E, ‖(α w : ℂ)‖ = 1)
    (D : P → ℂ → ℂ) (bad : harmonicAdjointPolynomials E D)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (ray : ∃ B : ℝ, ∀ t : ℝ, B < t → f t =
      (∏' w : {w : P // w ∉ E}, adjointEulerFactor w.val (α w.val) t) *
      (∏ w ∈ E, D w (adjointPrimePower w t))⁻¹)
    (z : ℂ) (hz : 1 < z.re) :
    harmonicTensorRankin E n α D z =
      (ttDeletedZeta (F:=F) ∅ z * Complex.Gammaℝ z ^ Fintype.card V) *
        (f z * adjointGammaFactor (fun v => n v + 1) z) := by
  let T := harmonicScalarExtension D
  let a := fun w => ![α w,(α w)⁻¹]
  have models : adjointDetModels E (fun w z => T w (adjointPrimePower w z)) := by
    intro w hw
    obtain ⟨I,ρ,N,g,hi,back,nil,temp,det⟩ := harmonic_scalar_extension E D bad w hw
    exact ⟨I,ρ,N,g,hi,back,nil,temp,fun s => det _⟩
  have cancel (z : ℂ) (hz : 1 < z.re) :
      adjointDetProduct E T z = ∏ w ∈ E, D w (adjointPrimePower w z) := by
    refine prod_congr rfl fun w _ => ?_
    have hn : 1-adjointPrimePower w z ≠ 0 := sub_ne_zero.mpr fun h =>
      (adjoint_prime_decay w z hz).2.ne (by rw [← h,norm_one])
    exact mul_div_cancel_left₀ _ hn
  have detRay : adjointDetRay E α T f := by
    obtain ⟨B,hB⟩ := ray
    refine ⟨max B 1,fun t ht => ?_⟩
    rw [cancel t (max_lt_iff.mp ht).2,hB t (max_lt_iff.mp ht).1]
  obtain ⟨β,hb,hm,hfRay,del⟩ := adjoint_det_ray_table E _ T f models unit detRay
  have good := adjoint_ray_product E unit hb hm hf hfRay z hz
  let localF := fun w => if w ∈ E then (D w (adjointPrimePower w z))⁻¹
    else adjointEulerFactor w (α w) z
  have gc : HasProd (fun w : {w : P // w ∉ E} => localF w.val)
      (f z * adjointDeletion E β z) :=
    good.congr_fun fun w => by simp [localF,w.property]
  have all := HasProd.compl_mul (s:=(E : Set P)) (f:=localF) gc (E.hasProd localF)
  have ex : ∏ w ∈ E, localF w = (adjointDeletion E β z)⁻¹ := by
    rw [← del z (zero_lt_one.trans hz),cancel z hz,← prod_inv_distrib]
    exact prod_congr rfl fun w hw => if_pos hw
  rw [ex,mul_assoc,mul_inv_cancel₀ ((adjoint_deletion_control E β hb).2 z
    (zero_lt_one.trans hz)).1,mul_one] at all
  obtain ⟨_,_,zp⟩ := tt_deleted_zeta (F:=F) ∅ z hz
  rw [prod_empty,mul_one] at zp
  have prodEq := (zp.mul all).tprod_eq
  have loc (w : P) : (1-adjointPrimePower w z)⁻¹ * localF w =
      if w ∈ E then (T w (adjointPrimePower w z))⁻¹ else
        ∏ u : Fin 2, ∏ v : Fin 2, (1-((a w u:ℂ)/(a w v:ℂ))*adjointPrimePower w z)⁻¹ := by
    by_cases hw : w ∈ E
    · simp [localF,hw,T,harmonicScalarExtension,mul_comm]
    rw [if_neg hw,adjoint_rankin_good_roots (a:=a) hm w hw (by simp [a]) z,
      adjoint_triple_good E hm w hw z]
    simp [localF,hw]
  simp only [loc] at prodEq
  unfold harmonicTensorRankin
  change (∏' w : P, if w ∈ E then (T w (adjointPrimePower w z))⁻¹ else
      ∏ u : Fin 2, ∏ v : Fin 2, (1-((a w u:ℂ)/(a w v:ℂ))*adjointPrimePower w z)⁻¹) *
    (∏ v : V, Complex.Gammaℂ z * Complex.Gammaℂ (z + (n v:ℂ))) = _
  rw [prodEq,adjoint_rankin_real_roots n z]
  ring

end Tensor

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

theorem harmonic_global_family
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
    (_classification : ∀ᶠ j in atTop, ∃ (bad : Finset ι) (lift : ι → Λ) (R : ι → P → ℂ → ℂ),
      harmonicRayRow E K₀ modulus X (ρ j) bad lift ∧
      let k := k₀ j
      let a := α₀ j
      (∀ i ∈ ρ j \ bad, let u := lift i
        cusp u ∧ (∀ y : ℝ, 0 < y → central u y = 1) ∧
        adjointDetModels E (fun v z => R i v (adjointPrimePower v z)) ∧
        adjointDetRay E (a i) (R i) (full u) ∧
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
    (pol : ℕ → ι → P → ℂ → ℂ) (f R : ℕ → ι → ℂ → ℂ)
    (_rows : ∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      harmonicAdjointPolynomials E (pol k i) ∧
      Differentiable ℂ (f k i) ∧
      (∃ B : ℝ, ∀ t : ℝ, B < t → f k i t =
        (∏' w : {w : P // w ∉ E}, adjointEulerFactor w.val (α₀ k i w.val) t) *
        (∏ w ∈ E, pol k i w (adjointPrimePower w t))⁻¹) ∧
      (∃ mr : MeromorphicAt (R k i) 1, mr.order = ((-1:ℤ) : WithTop ℤ)) ∧
      (∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
        R k i z = harmonicTensorRankin E (n₀ k) (α₀ k i) (pol k i) z)),
    let quotient := fun k i => harmonicRankinQuotient (R k i) Z
    (∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      harmonicGlobalMV η ξ s H α₀ η₁ (fun _ => Q) m μ k i
        (harmonicFullLocal E α₀ k i (pol k i)) (quotient k i 1)) →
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
    harmonic_family_completion E η Y₀ x H D Q hh₀ hK t r hr χ hs fc V inter sep exh fell irr bls
      N hN support γ e d compat ν ρ₀ μ₀ mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ η₁ m μ hm₁ hμ spec ram
      prod principal ind bern dim model
  refine ⟨ρ,tw,f₀,U,original,ht,iu,cont,mem,mul,diag,hw,classes,selected,negative,?_⟩
  intro G K₀ fld nf T modulus supp
  let inc := fun T (_ : ℕ) i => harmonicIncomplete T (a₁ i) (a₂ i) (G i)
  obtain ⟨X,one,finish⟩ := est G K₀ T modulus supp
  have signed := harmonic_original_signed E η Y₀ x H D Q t r hr χ hs fc V inter c γ e d out
    ρ tw original classes
  refine ⟨X,one,?_⟩
  intro Λ analytic level cusp central cond family full A ha series tz criterion classification
    Z mz pole zeta pol f R rows quotient globalLaw
  have unit (k : ℕ) (i : ι) (hi : i ∈ (ρ k).image tw) (w : P) (hw : w ∉ E) :
      ‖(α₀ k i w : ℂ)‖ = 1 := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact harmonic_image_unit _ _ (signed k j hj w hw).1 (signed k j hj w hw).2
  have row : ∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      harmonicAdjointPolynomials E (pol k i) ∧
      Differentiable ℂ (f k i) ∧
      (∃ B : ℝ, ∀ t : ℝ, B < t → f k i t =
        (∏' w : {w : P // w ∉ E}, adjointEulerFactor w.val (α₀ k i w.val) t) *
        (∏ w ∈ E, pol k i w (adjointPrimePower w t))⁻¹) ∧
      (∃ mr : MeromorphicAt (R k i) 1, mr.order = ((-1:ℤ) : WithTop ℤ)) ∧
      (∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
        R k i z = Z z * (f k i z * adjointGammaFactor (fun v => 2*H k v-1+1) z)) := by
    filter_upwards [rows] with k hk
    intro i hi
    obtain ⟨bad,hf,ray,mer,tensor⟩ := hk i hi
    refine ⟨bad,hf,ray,mer,?_⟩
    filter_upwards [tensor,zeta,self_mem_nhdsWithin] with z hz ez hz'
    rw [hz,ez]
    exact harmonic_tensor_factor E (n₀ k) (α₀ k i) (unit k i hi) (pol k i) bad
      (f k i) hf ray z hz'
  have endpoints := harmonic_global_endpoints E η ξ s L H α₀ x tw ρ η₁ (fun _ => Q) m μ
    v hm₁ hμ Z mz pole zeta pol f R (fun _ _ => 0) inc
    (row.mono fun k hk i hi => ⟨unit k i hi,hk i hi⟩) globalLaw
  refine finish (Λ:=Λ) analytic level cusp central cond family full A ha series tz criterion
    classification Z mz pole zeta pol f R row ?_ ?_
  · exact endpoints.1.mono fun k hk i hi => hk i hi E (Subset.refl _)
  exact Eventually.of_forall fun cut => endpoints.1.mono fun k hk i hi =>
    hk i hi (adjointCutoff E cut) subset_union_left

end QuadraticTwists.Hilbert.Hecke
