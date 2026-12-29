import HilbertHarmonicIndexedResidue

/-! §29, 6722–6739. The same Haar conversion on both supports. -/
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

def harmonicRankinQuotient (R Z : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z = 1 then limUnder (𝓝[≠] (1:ℂ)) (fun t => R t / Z t) else R z / Z z

theorem harmonic_quotient_regular (R Z : ℂ → ℂ)
    (mr : MeromorphicAt R 1) (pr : mr.order = ((-1:ℤ) : WithTop ℤ))
    (mz : MeromorphicAt Z 1) (pz : mz.order = ((-1:ℤ) : WithTop ℤ)) :
    AnalyticAt ℂ (harmonicRankinQuotient R Z) 1 ∧ harmonicRankinQuotient R Z 1 ≠ 0 ∧
    ∀ᶠ z in 𝓝[≠] (1:ℂ), Z z ≠ 0 ∧ harmonicRankinQuotient R Z z * Z z = R z := by
  obtain ⟨g,hg,ng,eg⟩ := mr.order_eq_int_iff.mp pr
  obtain ⟨b,hb,nb,eb⟩ := mz.order_eq_int_iff.mp pz
  have e : ∀ᶠ z in 𝓝[≠] (1:ℂ), Z z ≠ 0 ∧ R z / Z z = g z / b z := by
    filter_upwards [eg,eb,self_mem_nhdsWithin,
      (hb.continuousAt.eventually_ne nb).filter_mono nhdsWithin_le_nhds] with z er ez hz hn
    have ne : z-1 ≠ 0 := sub_ne_zero.mpr hz
    simp only [er,ez,zpow_neg_one,smul_eq_mul]
    exact ⟨mul_ne_zero (inv_ne_zero ne) hn,mul_div_mul_left _ _ (inv_ne_zero ne)⟩
  have hol := hg.div hb nb
  have lim : Tendsto (fun z => R z / Z z) (𝓝[≠] (1:ℂ)) (𝓝 (g 1 / b 1)) :=
    hol.continuousAt.continuousWithinAt.tendsto.congr' (e.mono fun _ h => h.2.symm)
  have val : harmonicRankinQuotient R Z 1 = g 1 / b 1 := by
    simp [harmonicRankinQuotient,lim.limUnder_eq]
  refine ⟨hol.congr ?_,val.symm ▸ div_ne_zero ng nb,?_⟩
  · apply eventually_nhdsWithin_iff.mp e |>.mono
    intro z hz
    by_cases he : z = 1
    · subst z
      exact val.symm
    simp only [harmonicRankinQuotient,if_neg he,Pi.div_apply]
    exact (hz he).2.symm
  filter_upwards [e,self_mem_nhdsWithin] with z hz he
  exact ⟨hz.1,by rw [harmonicRankinQuotient,if_neg (show z ≠ 1 from he),div_mul_cancel₀ _ hz.1]⟩

def harmonicDenAtOne (D : P → ℂ → ℂ) (w : P) : ℂ :=
  D w (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹

omit [Countable F] in
theorem harmonic_real_deleted (D : P → ℂ → ℂ) (L : ℂ → ℂ) (c A : ℂ)
    (unit : ∀ w ∉ E, ‖(α k i w : ℂ)‖ = 1)
    (eu : harmonicIndexedEuler E h α k i (harmonicScalarExtension D) L c)
    (res : limUnder (𝓝[≠] (1:ℂ)) (fun z => (z-1)*L z) / Complex.exp c = (K₀ : ℂ) * A) :
    let J := A / adjointGammaFactor (fun v => 2*h k v-1+1) 1 * ∏ w ∈ E, harmonicDenAtOne D w
    (J.re : ℂ) = J ∧ 0 < J.re ∧ (∀ w ∈ E, (harmonicDenAtOne D w)⁻¹ ≠ 0) ∧
    J * (∏ w ∈ E, (harmonicDenAtOne D w)⁻¹) *
      adjointGammaFactor (fun v => 2*h k v-1+1) 1 = A := by
  intro J
  obtain ⟨mer,models,ord,matchL⟩ := eu
  obtain ⟨real,pos,_⟩ := adjoint_intrinsic_pole E (α k i) unit (harmonicScalarExtension D)
    models (wt k) L c mer ord matchL
  have nz : (K₀ : ℂ) ≠ 0 := by exact_mod_cast (ideal_class_count_normalized F).2.2.1.ne'
  have eq (w : P) :
      (1-(Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹)⁻¹ *
      harmonicScalarExtension D w (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹ =
      harmonicDenAtOne D w := by
    have ne : (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) ≠ 1 := by
      exact_mod_cast (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).ne'
    exact inv_mul_cancel_left₀ (sub_ne_zero.mpr (fun e => ne (inv_eq_one.mp e.symm))) _
  have cancel (x : ℂ) : (K₀ : ℂ) * A / x / (K₀ : ℂ) = A / x := by
    rw [div_right_comm,mul_div_cancel_left₀ _ nz]
  simp only [res,eq,cancel] at real pos
  have ne : J ≠ 0 := fun e => pos.ne' (congrArg Complex.re e)
  have nd := (mul_ne_zero_iff.mp ne).2
  refine ⟨real,pos,fun w hw => inv_ne_zero (prod_ne_zero_iff.mp nd w hw),?_⟩
  unfold J
  rw [prod_inv_distrib,mul_assoc _ (∏ w ∈ E, harmonicDenAtOne D w),
    mul_inv_cancel₀ nd,mul_one,div_mul_cancel₀ _ (adjoint_arch_pole (wt k)).2]

def harmonicMeasuredMV (J : ℂ)
    (U : Finset P) (sub : E ⊆ U) (F₀ : ℂ → ℂ) : Prop :=
  ∀ (B : ∀ w, SpectralTest (N w).D (N w).h)
    (φ : FV) (Z : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : FR),
    let T := fun w (_ : w ∈ U) => { N w with B := B w }
    Continuous φ → (∃ f : block k i, ⇑f.val =ᵐ[traceVolume (finitePGLHaar F) η] φ) →
    TTSelectedWhittaker U T (fun w _ => x w i) (α k i) ξ s φ (h k) F₀ →
    (∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₀) = 1 →
    adjointEndpointFactors U T (fun w _ => x w i) ξ s φ (wt k) (α k i) Z R →
    ∀ g : ∀ w : P, w ∉ E → AdjointGoodData w, (∀ w hw, (g w hw).α = α k i w) →
      adjointEndpointRealLaw E U T (fun w _ => x w i) g (wt k) η₀ η₁ K₀ sub J
        (ttLineCoefficient U T ξ s φ)

variable (v₀ : InfinitePlace F)
    (hm : ∀ v, m v (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) =
      differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w)

include v₀ hm hμ in
omit [ξ.IsAddHaarMeasure] [ξ.Regular] in
theorem harmonic_measured_endpoint (D : P → ℂ → ℂ) (L : ℂ → ℂ) (c A : ℂ)
    (unit : ∀ w ∉ E, ‖(α k i w : ℂ)‖ = 1)
    (eu : harmonicIndexedEuler E h α k i (harmonicScalarExtension D) L c)
    (res : limUnder (𝓝[≠] (1:ℂ)) (fun z => (z-1)*L z) / Complex.exp c = (K₀ : ℂ) * A)
    (U : Finset P) (sub : E ⊆ U) (F₀ : ℂ → ℂ)
    (law : harmonicMeasuredMV E η ξ s N h α x η₁ block k i
      (A / adjointGammaFactor (fun v => 2*h k v-1+1) 1 * ∏ w ∈ E, harmonicDenAtOne D w)
      U sub F₀) :
    harmonicAdjointMV E η ξ s N h α x η₁ block m μ k i D A U F₀ := by
  obtain ⟨real,_,nz,eq⟩ := harmonic_real_deleted E h α k i D L c A unit eu res
  intro B φ Z R T cont rep sel norm fac g same
  have mv := law B φ Z R cont rep sel norm fac g same
  have good (w : P) (hw : w ∉ U) : (g w (fun e => hw (sub e))).α = α k i w := same w _
  have r := (adjoint_endpoint_real_iff E U T (fun w _ => x w i) g ξ s φ (wt k)
    η₀ η₁ K₀ m μ sub (α k i) good norm hm hμ (ttLineCoefficient U T ξ s φ)
    rfl v₀ _ (fun w => (harmonicDenAtOne D w)⁻¹) Z R fac).mpr ⟨nz,real,mv⟩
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
  unfold adjointEndpointCompleted at r
  rw [eq,loc] at r
  exact ⟨v₀,r⟩

include v₀ hm hμ in
omit [ξ.IsAddHaarMeasure] [ξ.Regular] in
theorem harmonic_paired_residue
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
    let law := fun k i U sub => harmonicMeasuredMV E η ξ s N h α x η₁ block k i
      (J k i) U sub (inc U k i)
    (∀ᶠ k in atTop, ∀ i ∈ carrier k, law k i E (Subset.refl _)) →
    (∀ᶠ cut in atTop, ∀ᶠ k in atTop, ∀ i ∈ carrier k,
      law k i (adjointCutoff E cut) subset_union_left) →
    0 < adjointMVConstant η₀ η₁ (adjointCompleteTwo F) K₀ ∧
    (∀ᶠ k in atTop, ∀ i ∈ carrier k,
      harmonicIndexedEuler E h α k i (T k i) (L k i) (c k i)) ∧
    (∀ᶠ k in atTop, ∀ i ∈ carrier k,
      harmonicImageMV E η ξ s N h α x η₁ block m μ k i (T k i) (L k i) (c k i)
        E (inc E k i)) ∧
    (∀ᶠ cut in atTop, ∀ᶠ k in atTop, ∀ i ∈ carrier k,
      harmonicImageMV E η ξ s N h α x η₁ block m μ k i (T k i) (L k i) (c k i)
        (adjointCutoff E cut) (inc (adjointCutoff E cut) k i)) := by
  intro A J L T law base enlarged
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
  have transfer : ∀ᶠ j in atTop, ∀ a ∈ carrier j, ∀ U sub, law j a U sub →
      harmonicImageMV E η ξ s N h α x η₁ block m μ j a (T j a) (L j a) (c j a)
        U (inc U j a) := by
    filter_upwards [rows,paired] with j hj hp
    intro a ha U hu mv
    obtain ⟨eu,_,res,mvEq⟩ := hp a ha
    apply (mvEq U (inc U j a)).mp
    exact harmonic_measured_endpoint E η ξ s N h α x η₁ block m μ j a v₀ hm hμ
      (D j a) (L j a) (c j a) (A j a 1) (hj a ha).1 eu res U hu _ mv
  refine ⟨adjoint_mv_constant_pos η₀ η₁ (adjoint_complete_two F).1
    (ideal_class_count_normalized F).2.2.1,?_,?_,?_⟩
  · filter_upwards [paired] with j hj
    exact fun a ha => (hj a ha).1
  · filter_upwards [transfer,base] with j tj bj
    exact fun a ha => tj a ha E (Subset.refl _) (bj a ha)
  filter_upwards [enlarged] with cut hc
  filter_upwards [transfer,hc] with j tj cj
  exact fun a ha => tj a ha (adjointCutoff E cut) subset_union_left (cj a ha)

end QuadraticTwists.Hilbert.Hecke
