import HilbertHarmonicPairedResidue

/-! §29, lines 6722–6739. Specialize a single global Whittaker norm law in the
Michel–Venkatesh measures before making any change of Haar measure. -/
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

local notation "ψ" => mixedDomainChar (F:=F) mixedTraceChar

/-- The completed norm identity for a nonzero vector with global factored
Whittaker function and spherical tail. No selected support, spectral test,
good-place auxiliary vector or deleted special value occurs here. -/
def harmonicGlobalMV (a : P → ℂ) (A : ℂ) : Prop :=
  ∀ (φ : FV) (W : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (Y : FR),
    Continuous φ → (∃ f : block k i, ⇑f.val =ᵐ[traceVolume (finitePGLHaar F) η] φ) →
    (∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₁) ≠ 0 →
    (∀ᶠ w in cofinite, MixedSphericalTable w (W w) (α k i w)) →
    (∀ z : TraceGroup F, whittakerAxis ψ ξ s φ z =
      (∏ᶠ w, W w (z.1 w)) * ∏ v, Y v (z.2 v)) →
    (↑(∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₁) : ℂ) * ↑K₀ =
      2 * adjointCompleteZeta F 2 * ↑(Real.sqrt (absDiscWW F)) * A *
      (∏ v, (↑(∫ y : ℝˣ, ‖Y v (mellinDiag y.val y.ne_zero)‖^2 ∂m v) : ℂ) /
        ((Complex.Gammaℝ 1 / Complex.Gammaℝ 2) *
        (Complex.Gammaℝ (1+1) * Complex.Gammaℂ (1+↑(2*h k v-1+1:ℕ)-1)))) *
      (∏' w, adjointSelectedRatio w (W w) (a w) (μ w))

def harmonicFullLocal (D : P → ℂ → ℂ) (w : P) : ℂ :=
  if w ∈ E then (harmonicDenAtOne D w)⁻¹ else adjointEulerFactor w (α k i w) 1

variable (v₀ : InfinitePlace F)
    (hm : ∀ v, m v (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) =
      differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w)

include v₀ in
omit [ξ.IsAddHaarMeasure] [ξ.Regular] [∀ j, (m j).IsHaarMeasure]
    [∀ w, (μ w).IsHaarMeasure] in
theorem harmonic_global_specialize (D : P → ℂ → ℂ) (A : ℂ)
    (mv : harmonicGlobalMV η ξ s h α η₁ block m μ k i (harmonicFullLocal E α k i D) A)
    (U : Finset P) (F₀ : ℂ → ℂ) :
    harmonicAdjointMV E η ξ s N h α x η₁ block m μ k i D A U F₀ := by
  intro B φ W R T cont rep _ norm fac g same
  let ρ := ttLineCoefficient U T ξ s φ
  let Y := fun (v : V) (t : RealPGL) => (if v = v₀ then ρ else 1) * R v t
  have eq (z : TraceGroup F) : whittakerAxis ψ ξ s φ z =
      (∏ᶠ w, W w (z.1 w)) * ∏ v, Y v (z.2 v) := by
    have one : (∏ v : V, if v = v₀ then ρ else 1) = ρ := by simp
    simp only [fac.1,Y,prod_mul_distrib,one]
    exact mul_left_comm _ _ _
  have nz : (∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₁) ≠ 0 := by
    rw [adjoint_haar_domain η₀ η₁,norm,mul_one]
    exact_mod_cast (Measure.haarScalarFactor_pos_of_isHaarMeasure η₁ η₀).ne'
  have tail : ∀ᶠ w in cofinite, MixedSphericalTable w (W w) (α k i w) := by
    filter_upwards [U.finite_toSet.compl_mem_cofinite] with w hw
    exact fac.2.2.2 w hw
  have raw := mv φ W Y cont rep nz tail eq
  have loc : harmonicFullLocal E α k i D = fun w =>
      if w ∈ E then (harmonicDenAtOne D w)⁻¹
        else adjointEulerFactor w (adjointNormParam E g w) 1 := by
    funext w
    by_cases hw : w ∈ E
    · simp [harmonicFullLocal,hw]
    simp [harmonicFullLocal,hw,adjointNormParam,same]
  rw [loc] at raw
  have ne : (K₀ : ℂ) ≠ 0 := by exact_mod_cast (ideal_class_count_normalized F).2.2.1.ne'
  refine ⟨v₀,?_⟩
  dsimp only
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact (eq_div_iff ne).mpr raw

include hm hμ in
omit [ξ.IsAddHaarMeasure] [ξ.Regular] in
theorem harmonic_endpoint_measured (D : P → ℂ → ℂ) (L : ℂ → ℂ) (c A : ℂ)
    (unit : ∀ w ∉ E, ‖(α k i w : ℂ)‖ = 1)
    (eu : harmonicIndexedEuler E h α k i (harmonicScalarExtension D) L c)
    (res : limUnder (𝓝[≠] (1:ℂ)) (fun z => (z-1)*L z) / Complex.exp c = (K₀ : ℂ) * A)
    (U : Finset P) (sub : E ⊆ U) (F₀ : ℂ → ℂ)
    (mv : harmonicAdjointMV E η ξ s N h α x η₁ block m μ k i D A U F₀) :
    harmonicMeasuredMV E η ξ s N h α x η₁ block k i
      (A / adjointGammaFactor (fun v => 2*h k v-1+1) 1 * ∏ w ∈ E, harmonicDenAtOne D w)
      U sub F₀ := by
  obtain ⟨_,_,_,eq⟩ := harmonic_real_deleted E h α k i D L c A unit eu res
  intro B φ Z R T cont rep sel norm fac g same
  obtain ⟨v₁,r⟩ := mv B φ Z R cont rep sel norm fac g same
  have good (w : P) (hw : w ∉ U) : (g w (fun e => hw (sub e))).α = α k i w := same w _
  have loc : adjointSelectedValue E g (fun w => (harmonicDenAtOne D w)⁻¹) =
      fun w => if w ∈ E then (harmonicDenAtOne D w)⁻¹
        else adjointEulerFactor w (adjointNormParam E g w) 1 := by
    funext w
    by_cases hw : w ∈ E
    · simp only [adjointSelectedValue,if_pos hw]
    rw [adjointSelectedValue,if_neg hw,if_neg hw,adjoint_norm_local_value E g _ w hw,
      adjointNormParam,dif_pos hw]
    simp only [adjointEulerFactor,goodEuler,adjointPrimePower,adjointQ,Complex.ofReal_natCast,
      Complex.cpow_neg_one,mul_inv,inv_pow]
    ac_rfl
  refine ((adjoint_endpoint_real_iff E U T (fun w _ => x w i) g ξ s φ (wt k)
    η₀ η₁ K₀ m μ sub (α k i) good norm hm hμ (ttLineCoefficient U T ξ s φ)
    rfl v₁ _ (fun w => (harmonicDenAtOne D w)⁻¹) Z R fac).mp ?_).2.2
  unfold adjointEndpointCompleted
  rw [eq,loc]
  exact r

include v₀ hm hμ in
omit [ξ.IsAddHaarMeasure] [ξ.Regular] in
theorem harmonic_global_endpoints
    (Z : ℂ → ℂ) (mz : MeromorphicAt Z 1) (pole : mz.order = ((-1:ℤ) : WithTop ℤ))
    (zeta : ∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
      Z z = ttDeletedZeta (F:=F) ∅ z * Complex.Gammaℝ z ^ Fintype.card V)
    (D : ℕ → ι → P → ℂ → ℂ) (f R : ℕ → ι → ℂ → ℂ) (c : ℕ → ι → ℂ)
    (inc : Finset P → ℕ → ι → ℂ → ℂ)
    (rows : ∀ᶠ k in atTop, ∀ i ∈ carrier k,
      (∀ w ∉ E, ‖(α k i w : ℂ)‖ = 1) ∧ harmonicAdjointPolynomials E (D k i) ∧
      Differentiable ℂ (f k i) ∧
      (∃ B : ℝ, ∀ t : ℝ, B < t → f k i t =
        (∏' w : {w : P // w ∉ E}, adjointEulerFactor w.val (α k i w.val) t) *
        (∏ w ∈ E, D k i w (adjointPrimePower w t))⁻¹) ∧
      (∃ mr : MeromorphicAt (R k i) 1, mr.order = ((-1:ℤ) : WithTop ℤ)) ∧
      (∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
        R k i z = Z z * (f k i z * adjointGammaFactor (fun v => 2*h k v-1+1) z))) :
    let A := fun k i => harmonicRankinQuotient (R k i) Z
    let J := fun k i => A k i 1 / adjointGammaFactor (fun v => 2*h k v-1+1) 1 *
      ∏ w ∈ E, harmonicDenAtOne (D k i) w
    let L := fun k i z => Complex.exp (c k i*z) * (Z z * A k i z)
    let T := fun k i => harmonicScalarExtension (D k i)
    (∀ᶠ k in atTop, ∀ i ∈ carrier k,
      harmonicGlobalMV η ξ s h α η₁ block m μ k i (harmonicFullLocal E α k i (D k i)) (A k i 1)) →
    (∀ᶠ k in atTop, ∀ i ∈ carrier k, ∀ U (sub : E ⊆ U),
      harmonicMeasuredMV E η ξ s N h α x η₁ block k i (J k i) U sub (inc U k i)) ∧
    0 < adjointMVConstant η₀ η₁ (adjointCompleteTwo F) K₀ ∧
    (∀ᶠ k in atTop, ∀ i ∈ carrier k,
      harmonicIndexedEuler E h α k i (T k i) (L k i) (c k i)) ∧
    (∀ᶠ k in atTop, ∀ i ∈ carrier k,
      harmonicImageMV E η ξ s N h α x η₁ block m μ k i (T k i) (L k i) (c k i)
        E (inc E k i)) ∧
    (∀ᶠ cut in atTop, ∀ᶠ k in atTop, ∀ i ∈ carrier k,
      harmonicImageMV E η ξ s N h α x η₁ block m μ k i (T k i) (L k i) (c k i)
        (adjointCutoff E cut) (inc (adjointCutoff E cut) k i)) := by
  intro A J L T globalLaw
  have sub : 𝓝[{z : ℂ | 1 < z.re}] 1 ≤ 𝓝[≠] (1 : ℂ) :=
    nhdsWithin_mono _ (fun z hz => show z ≠ 1 from fun e => by
      change 1 < z.re at hz
      simp [e] at hz)
  have paired := harmonic_twisted_residue E η ξ s N h α x tw s₀ η₁ block m μ
    Z mz pole zeta D f A c (by
      filter_upwards [rows] with j hj
      intro a ha
      obtain ⟨unit,bad,hf,ray,⟨mr,pr⟩,arch⟩ := hj a ha
      obtain ⟨hol,nz,eq⟩ := harmonic_quotient_regular (R j a) Z mr pr mz pole
      refine ⟨unit,bad,hf,ray,hol,nz,?_⟩
      filter_upwards [arch,eq.filter_mono sub] with z hz he
      exact mul_right_cancel₀ he.1 (he.2.trans (hz.trans (mul_comm _ _))))
  have chosen : ∀ᶠ k in atTop, ∀ i ∈ carrier k, ∀ U,
      harmonicAdjointMV E η ξ s N h α x η₁ block m μ k i (D k i) (A k i 1) U (inc U k i) := by
    filter_upwards [globalLaw] with j hj
    intro a ha U
    exact harmonic_global_specialize E η ξ s N h α x η₁ block m μ j a v₀
      (D j a) (A j a 1) (hj a ha) U _
  have images : ∀ᶠ k in atTop, ∀ i ∈ carrier k, ∀ U,
      harmonicImageMV E η ξ s N h α x η₁ block m μ k i (T k i) (L k i) (c k i) U (inc U k i) := by
    filter_upwards [chosen,paired] with j hj hp
    exact fun a ha U => ((hp a ha).2.2.2 U _).mp (hj a ha U)
  refine ⟨?_,adjoint_mv_constant_pos η₀ η₁ (adjoint_complete_two F).1
    (ideal_class_count_normalized F).2.2.1,?_,?_,?_⟩
  · filter_upwards [chosen,paired,rows] with j hj hp hr
    intro a ha U hu
    obtain ⟨eu,_,res,_⟩ := hp a ha
    exact harmonic_endpoint_measured E η ξ s N h α x η₁ block m μ j a hm hμ
      (D j a) (L j a) (c j a) (A j a 1) (hr a ha).1 eu res U hu _ (hj a ha U)
  · filter_upwards [paired] with j hj
    exact fun a ha => (hj a ha).1
  · filter_upwards [images] with j hj
    exact fun a ha => hj a ha E
  exact Eventually.of_forall fun cut => images.mono fun j hj a ha => hj a ha (adjointCutoff E cut)

end QuadraticTwists.Hilbert.Hecke
