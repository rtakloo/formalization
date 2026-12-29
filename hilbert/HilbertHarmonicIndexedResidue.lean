import HilbertHarmonicIndexedRankin

/-! §29, 6722–6739. Common normalization of both Whittaker endpoints. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
open QuadraticTwists.Moments Finset
variable {ι : Type}
variable (E : Finset (FinitePlace F))
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst axisMeas axisInv hHaar
variable (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F))
attribute [local instance] trace_product_haar
variable (N : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
    (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (h : ℕ → InfinitePlace F → ℕ)
    (α : ℕ → ι → FinitePlace F → ℂˣ)

variable (x : ∀ w, ι → (N w).D.Ω)
    (tw : ι → ι) (s₀ : ℕ → Finset ι)
local notation "carrier" => fun k => Finset.image tw (s₀ k)
local notation "η₀" => Measure.prod (finitePGLHaar F) (Measure.pi η)
local notation "wt" => fun k j => 2*h k j-1
variable (η₁ : Measure (TraceGroup F)) [η₁.IsHaarMeasure]
variable (block : ℕ → ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (m : InfinitePlace F → Measure ℝˣ) [∀ j, (m j).IsHaarMeasure]
    (μ : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
local notation "FV" => TraceQuotient F → ℂ
local notation "FR" => V → RealPGL → ℂ


local notation "Γ" => MonoidHom.range (diagonalPGL F)
variable (k : ℕ) (i : ι)
local notation "K₀" => idealClassResidue F

def harmonicAdjointMV (D : P → ℂ → ℂ) (A : ℂ)
    (U : Finset P) (F₀ : ℂ → ℂ) : Prop :=
  ∀ (B : ∀ w, SpectralTest (N w).D (N w).h)
    (φ : FV) (Z : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : FR),
    let T := fun w (_ : w ∈ U) => { N w with B := B w }
    Continuous φ → (∃ f : block k i, ⇑f.val =ᵐ[traceVolume (finitePGLHaar F) η] φ) →
    TTSelectedWhittaker U T (fun w _ => x w i) (α k i) ξ s φ (h k) F₀ →
    (∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₀) = 1 →
    adjointEndpointFactors U T (fun w _ => x w i) ξ s φ (wt k) (α k i) Z R →
    ∀ g : ∀ w : P, w ∉ E → AdjointGoodData w, (∀ w hw, (g w hw).α = α k i w) →
      ∃ v₀ : V,
      (let T := fun w (_ : w ∈ U) => { N w with B := B w }
      (↑(∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₁) : ℂ) =
        2 * adjointCompleteZeta F 2 * ↑(Real.sqrt (absDiscWW F)) / ↑K₀ *
        A *
        (∏ v, (↑(∫ y : ℝˣ, ‖(if v = v₀ then ttLineCoefficient U T ξ s φ else 1) *
            R v (mellinDiag y.val y.ne_zero)‖^2 ∂m v) : ℂ) /
          ((Complex.Gammaℝ 1 / Complex.Gammaℝ 2) *
          (Complex.Gammaℝ (1+1) * Complex.Gammaℂ (1+↑(2*h k v-1+1:ℕ)-1)))) *
        (∏' w, adjointSelectedRatio w (Z w) (if w ∈ E then (D w (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹)⁻¹
          else adjointEulerFactor w (adjointNormParam E g w) 1) (μ w)))

omit [Countable F] in
theorem harmonic_zeta_normalization (Z : ℂ → ℂ)
    (mz : MeromorphicAt Z 1) (pole : mz.order = ((-1:ℤ) : WithTop ℤ))
    (zeta : ∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
      Z z = ttDeletedZeta (F:=F) ∅ z * Complex.Gammaℝ z ^ Fintype.card V) :
    limUnder (𝓝[≠] (1:ℂ)) (fun z => (z-1)*Z z) = (K₀ : ℂ) := by
  obtain ⟨hd,_,_,_,C',hc,count,_⟩ := ideal_class_count_normalized F
  have limit := (adjoint_complete_residue hd hc count).2
  obtain ⟨r,_,hr⟩ := adjoint_simple_residue mz pole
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
  rw [hr.limUnder_eq]
  apply tendsto_nhds_unique (hr.comp (path.mono_right sub))
  apply limit.congr'
  filter_upwards [path.eventually zeta] with t ht
  simp only [Function.comp_apply,ht,adjointCompleteZeta]
  ring

omit [∀ j, (η j).IsHaarMeasure] [ξ.IsAddHaarMeasure] [ξ.Regular] [η₁.IsHaarMeasure]
  [∀ j, (m j).IsHaarMeasure] [∀ w, (μ w).IsHaarMeasure] in
theorem harmonic_adjoint_mv_iff (D : P → ℂ → ℂ) (A : ℂ) (L : ℂ → ℂ) (c : ℂ)
    (res : limUnder (𝓝[≠] (1:ℂ)) (fun z => (z-1)*L z) / Complex.exp c = (K₀ : ℂ) * A)
    (U : Finset P) (F₀ : ℂ → ℂ) :
    harmonicAdjointMV E η ξ s N h α x η₁ block m μ k i D A U F₀ ↔
    harmonicImageMV E η ξ s N h α x η₁ block m μ k i (harmonicScalarExtension D) L c U F₀ := by
  have nz : (K₀ : ℂ) ≠ 0 := by exact_mod_cast (ideal_class_count_normalized F).2.2.1.ne'
  have local_eq (w : P) :
      (1-(Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹) /
        harmonicScalarExtension D w (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹ =
        (D w (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹)⁻¹ := by
    have ne : (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) ≠ 1 := by
      exact_mod_cast (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).ne'
    have nn : 1-(Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹ ≠ 0 :=
      sub_ne_zero.mpr (fun e => ne (inv_eq_one.mp e.symm))
    rw [harmonicScalarExtension,div_eq_mul_inv,mul_inv,← mul_assoc,mul_inv_cancel₀ nn,one_mul]
  simp only [harmonicAdjointMV,harmonicImageMV,adjointImageIntegral,res,
    mul_div_cancel_left₀ _ nz,local_eq]

/- Choose the completed product before either support. The same MV formula
in terms of the trace-free determinant and A(1) works for both. -/
omit [∀ j, (η j).IsHaarMeasure] [ξ.IsAddHaarMeasure] [ξ.Regular] [η₁.IsHaarMeasure]
  [∀ j, (m j).IsHaarMeasure] [∀ w, (μ w).IsHaarMeasure] in
theorem harmonic_twisted_residue
    (Z : ℂ → ℂ) (mz : MeromorphicAt Z 1) (pole : mz.order = ((-1:ℤ) : WithTop ℤ))
    (zeta : ∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
      Z z = ttDeletedZeta (F:=F) ∅ z * Complex.Gammaℝ z ^ Fintype.card V)
    (D : ℕ → ι → P → ℂ → ℂ) (f A : ℕ → ι → ℂ → ℂ) (c : ℕ → ι → ℂ)
    (rows : ∀ᶠ k in atTop, ∀ i ∈ carrier k,
      (∀ w ∉ E, ‖(α k i w : ℂ)‖ = 1) ∧ harmonicAdjointPolynomials E (D k i) ∧
      Differentiable ℂ (f k i) ∧
      (∃ B : ℝ, ∀ t : ℝ, B < t → f k i t =
        (∏' w : {w : P // w ∉ E}, adjointEulerFactor w.val (α k i w.val) t) *
        (∏ w ∈ E, D k i w (adjointPrimePower w t))⁻¹) ∧
      AnalyticAt ℂ (A k i) 1 ∧ A k i 1 ≠ 0 ∧
      (∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
        A k i z = f k i z * adjointGammaFactor (fun v => 2*h k v-1+1) z)) :
    let L := fun k i z => Complex.exp (c k i*z) * (Z z * A k i z)
    let T := fun k i => harmonicScalarExtension (D k i)
    ∀ᶠ k in atTop, ∀ i ∈ carrier k,
      harmonicIndexedEuler E h α k i (T k i) (L k i) (c k i) ∧
      adjointDetRay E (α k i) (T k i) (f k i) ∧
      limUnder (𝓝[≠] (1:ℂ)) (fun z => (z-1)*L k i z) / Complex.exp (c k i) =
        (K₀ : ℂ) * A k i 1 ∧
      ∀ U F₀, harmonicAdjointMV E η ξ s N h α x η₁ block m μ k i (D k i) (A k i 1) U F₀ ↔
        harmonicImageMV E η ξ s N h α x η₁ block m μ k i (T k i) (L k i) (c k i) U F₀ := by
  intro L T
  have norm := harmonic_zeta_normalization Z mz pole zeta
  filter_upwards [rows] with j hj
  intro a ha
  obtain ⟨unit,bad,hf,ray,hol,nz,arch⟩ := hj a ha
  obtain ⟨_,det,eu,res,_⟩ := harmonic_indexed_rankin E h α j a unit (D j a) bad
    (f j a) Z (A j a) (L j a) (c j a) hf ray mz pole hol nz
    (Eventually.of_forall fun _ => rfl) zeta arch
  rw [norm] at res
  exact ⟨eu,det,res,harmonic_adjoint_mv_iff E η ξ s N h α x η₁ block m μ j a
    (D j a) (A j a 1) (L j a) (c j a) res⟩

end QuadraticTwists.Hilbert.Hecke
