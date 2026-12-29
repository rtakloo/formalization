import HilbertHarmonicImageResidue
/-! §22, 5057–5071. Construct the completed zeta germ and use one standard L-function on both signs. -/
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

open Asymptotics
omit [Countable F] in
theorem harmonic_zeta_error_analytic (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    AnalyticAt ℂ (ttZetaError F (idealClassResidue F)) 1 := by
  let κ := idealClassResidue F
  let δ := 1 / (Module.finrank ℚ F : ℝ)
  obtain ⟨hd,_,_,_,C,hc,count,_⟩ := ideal_class_count_normalized F
  change 0 < δ at hd
  let g := (Set.Ioi (1:ℝ)).indicator (ttZetaIntegrand F κ 1)
  have hi : IntegrableOn (ttZetaIntegrand F κ 1) (Set.Ioi 1) := by
    refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt
      (by linarith : -1-δ/2 < -1) zero_lt_one).const_mul C)
      (tt_zeta_meas F κ 1 (by simp)) ?_
    exact tt_zeta_bound hc count 1 (by change 1-δ/2 < (1:ℂ).re; rw [Complex.one_re]; linarith)
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioi).mpr hi
  have ht : g =O[atTop] fun x => x ^ (-(1+δ)) := by
    refine isBigO_iff.mpr ⟨C,?_⟩
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have hx0 := zero_lt_one.trans hx
    rw [show g x = _ from Set.indicator_of_mem (show x ∈ Set.Ioi 1 from hx)
      (ttZetaIntegrand F κ 1),ttZetaIntegrand,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    refine le_trans (mul_le_mul_of_nonneg_right (count x hx.le) (by positivity)) ?_
    rw [mul_assoc,← Real.rpow_add hx0]
    change C * x ^ (1-δ+(-(1:ℂ)-1).re) ≤ _
    simp only [Complex.sub_re,Complex.neg_re,Complex.one_re]
    rw [show 1-δ+(-1-1) = -(1+δ) by ring]
  have hb : g =O[𝓝[>] 0] fun x => x ^ (-(0:ℝ)) := by
    refine isBigO_iff.mpr ⟨1,?_⟩
    filter_upwards [(show ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 from (gt_mem_nhds (show (0:ℝ) < 1 by norm_num) : ∀ᶠ x in 𝓝 (0:ℝ), x < 1).filter_mono nhdsWithin_le_nhds)] with x hx
    have hn : x ∉ Set.Ioi (1:ℝ) := not_lt.mpr (le_of_lt hx)
    simp [g,hn]
  have eq : ttZetaError F κ = (mellin g) ∘ (fun z : ℂ => 2-z) := by
    funext z
    unfold ttZetaError
    have ident : (fun x : ℝ => (x:ℂ)^(2-z-1) * g x) =
        (Set.Ioi (1:ℝ)).indicator (ttZetaIntegrand F κ z) := by
      funext x
      by_cases hx : x ∈ Set.Ioi (1:ℝ)
      · have ne : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
          (zero_lt_one.trans (show 1 < x from hx)).ne'
        simp only [g,Set.indicator_of_mem hx,ttZetaIntegrand]
        rw [mul_left_comm,← Complex.cpow_add _ _ ne]
        rw [show 2-z-1+(-(1:ℂ)-1) = -z-1 by ring]
      simp [g,hx]
    simp only [Function.comp_apply,mellin,smul_eq_mul]
    rw [ident,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      Set.Ioi_inter_Ioi,max_eq_left zero_le_one]
  have hm : DifferentiableOn ℂ (mellin g) {u | 0 < u.re ∧ u.re < 1+δ} :=
    fun _ hu => (mellin_differentiableAt_of_isBigO_rpow
      hg.integrableOn.locallyIntegrableOn ht hu.2 hb hu.1).differentiableWithinAt
  change AnalyticAt ℂ (ttZetaError F κ) 1
  rw [eq]
  refine AnalyticAt.comp (hm.analyticAt ?_) (by fun_prop)
  refine ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds ?_
  simp
  all_goals linarith

def harmonicCompletedGerm (F : Type) [Field F] [NumberField F] (s : ℂ) :=
  (s-1)⁻¹ * (ttZetaRegular F (idealClassResidue F) (s-1) *
    Complex.Gammaℝ s ^ Fintype.card (InfinitePlace F))

theorem harmonic_completed_germ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    ∃ mz : MeromorphicAt (harmonicCompletedGerm F) 1,
      mz.order = ((-1:ℤ) : WithTop ℤ) ∧
      ∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
        harmonicCompletedGerm F z = ttDeletedZeta (F:=F) ∅ z *
          Complex.Gammaℝ z ^ Fintype.card (InfinitePlace F) := by
  obtain ⟨hd,_,hk,_,C,hc,count,_⟩ := ideal_class_count_normalized F
  let κ := idealClassResidue F
  have ga : AnalyticAt ℂ Complex.Gammaℝ 1 := by
    simpa only [Pi.inv_def,inv_inv] using
      (Complex.differentiable_Gammaℝ_inv.analyticAt 1).inv (by simp)
  have reg : AnalyticAt ℂ (fun s => ttZetaRegular F κ (s-1)) 1 := by
    have he : AnalyticAt ℂ (ttZetaError F κ) 1 := harmonic_zeta_error_analytic F
    simp only [ttZetaRegular,add_sub_cancel]
    exact analyticAt_id.mul (analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul he))
  have num := reg.mul (ga.pow (Fintype.card (InfinitePlace F)))
  have lin : AnalyticAt ℂ (fun s : ℂ => s-1) 1 := by fun_prop
  have mz : MeromorphicAt (harmonicCompletedGerm F) 1 := lin.meromorphicAt.inv.mul' num.meromorphicAt
  refine ⟨mz,mz.order_eq_int_iff.mpr ⟨_,num,?_,?_⟩,?_⟩
  · simp [tt_zeta_zero,κ,hk.ne']
  · filter_upwards with z
    simp [harmonicCompletedGerm,κ,smul_eq_mul]
  filter_upwards [self_mem_nhdsWithin] with z hz
  change 1 < z.re at hz
  have h : 0 < (z-1).re := by simpa using hz
  have hn : z-1 ≠ 0 := by intro e; simp [e] at h
  rw [harmonicCompletedGerm,tt_zeta_regular hd hc count _ h,add_sub_cancel,
    ← mul_assoc,inv_mul_cancel_left₀ hn]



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

theorem harmonic_prescribed_norm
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
      (∀ k, ∀ i ∈ ρ k, harmonicStandardFE Δ q₀ (k₀ k)
        (fun w => (D w).label (x w (tw i))) (G (tw i))) →
      ((∀ k, phase k = -1 → ∀ i ∈ ρ k, G (tw i) (1/2) = 0) ∧
      ∀ (_mult : ∀ k, ∀ i ∈ ρ k, ∀ j ∈ ρ k, (∀ w, x w i = x w j) → i = j),
      ∀ (K₀ : Xχ → Type) [∀ e, Field (K₀ e)] [∀ e, NumberField (K₀ e)]
        [∀ a, Algebra F (K₀ a)],
      ∃ (T : ∀ a, Finset (FinitePlace (K₀ a))) (modulus : ∀ a, FinitePlace (K₀ a) → ℕ),
      (∀ a, ∀ u ∉ T a, modulus a u = 0) ∧
      (∀ a u, u ∈ T a ↔ ∃ v ∈ E,
        u.maximalIdeal.asIdeal ∣ v.maximalIdeal.asIdeal.map (algebraMap (𝓞 F) (𝓞 (K₀ a)))) ∧
      (∀ a u, modulus a u = 2 * localExponent N (harmonicBelow F (K₀ a) u)) ∧

      ∃ X : Finset Xχ, 1 ∈ X ∧
      ∀ {Λ : Type}
    (_analytic : ∀ k i, adm k i →
      Differentiable ℂ (G i) ∧ ∃ c d, harmonicFullRay c d (G i) ∧
        ∀ w, harmonicNewRoots w (L w) (D w) (x w i) (c w) (d w))
    (cusp : Λ → Prop) (central : Λ → ℝ → ℂ) (cond : Λ → ℝ)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ) (A : ℝ) (_ha : 0 ≤ A)
    (_series : ∀ Q u, u ∈ family Q → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (_tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        A * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (_criterion : ∀ B u, u ∈ family B ↔ cusp u ∧
      (∀ t : ℝ, 0 < t → central u t = 1) ∧ cond u ≤ B)
    (pol : ℕ → ι → P → ℂ → ℂ) (other : ℕ → ι → ℂ → ℂ)
    (places : ℕ → ι → Finset P) (cost : ℕ → ι → P → ℝ)
    (lifts : ℕ → ι → Λ)
    (_witness : ∀ᶠ j in atTop, let lift := lifts j
    (∃ (ω : ι → Xχ) (agree : ι → ι → P → Prop)
      (induces : ∀ a, (mellinClass (K₀ a) →* ℂˣ) → ι → Prop)
      (arch : ∀ a, (InfinitePlace F → Bool) → InfiniteAdeleRing (K₀ a) → ℂˣ),
      (∀ i ∈ ρ j, ∀ h ∈ ρ j, ω i = ω h) ∧
      (∀ i ∈ ρ j, ∀ h ∈ ρ j, cusp (lift i) → cusp (lift h) → lift i = lift h →
        ∀ᶠ w in cofinite, agree i h w) ∧
      (∀ i ∈ ρ j, ∀ h ∈ ρ j, cusp (lift i) → cusp (lift h) → (∀ᶠ w in cofinite, agree i h w) →
        ∃ ψ, harmonicContinuousWitness Y₀ x ω ψ i h) ∧
      (∀ a θ i h, i ∈ ρ j → h ∈ ρ j → ¬ cusp (lift i) → ¬ cusp (lift h) →
        induces a θ i → induces a θ h → i = h) ∧
    (∀ i ∈ ρ j, ¬ cusp (lift i) → ∃ a : Xχ, a ≠ 1 ∧ harmonicContinuousWitness Y₀ x ω a i i ∧
      ∃ (sign : InfinitePlace F → Bool) (θ : mellinClass (K₀ a) →* ℂˣ)
        (ν : ∀ w : FinitePlace (K₀ a), (fieldAt w)ˣ →* ℂˣ),
      induces a θ i ∧
      (∀ y : (AdeleRing (𝓞 (K₀ a)) (K₀ a))ˣ,
        θ (y : mellinClass (K₀ a)) = arch a sign y.val.1 * ∏ᶠ w, ν w (mellinFiniteUnit w y)) ∧
      (∀ w, ∀ᶠ z in 𝓝 (1 : (fieldAt w)ˣ), ν w z = 1) ∧
      ∀ w, harmonicInducingFormula (harmonicBelow F (K₀ a) w) w (ν w)
        ((D (harmonicBelow F (K₀ a) w)).label (x (harmonicBelow F (K₀ a) w) i)).1)))
    (_parameters : ∀ᶠ k in atTop, ∀ i ∈ ρ k,
      E ⊆ places k i ∧
      (∀ w ∈ places k i, harmonicPairedParameter w (cost k i w)
        (if w ∈ E then (c w : ℝ) else 0) (pol k i w) (pol k (tw i) w) (w ∈ E)) ∧
      (¬ cusp (lifts k i) → Differentiable ℂ (other k i) ∧
        adjointDetRay E (α₀ k i) (harmonicScalarExtension (pol k i)) (other k i)))
    (_lifts : ∀ᶠ j in atTop, ∀ i ∈ ρ j, let u := lifts j i
      cusp u → (∀ y : ℝ, 0 < y → central u y = 1) ∧
        adjointDetRay E (α₀ j i) (harmonicScalarExtension (pol j i)) (full u) ∧
        ∃ (param : InfinitePlace F → Fin 3 → ℝ) (ε : ℂ) (bound b : ℝ),
        let k := k₀ j
        let N := ((Int.natAbs (NumberField.discr F):ℝ)^3) * adjointFiniteCost (places j i) (cost j i)
        (∀ v, param v = ![1,(k v:ℝ)-1,(k v:ℝ)]) ∧
        cond u = N * (∏ v, ∏ j, (3 + |param v j|)) ∧ ‖ε‖ = 1 ∧ 0 ≤ b ∧
        (∀ z : ℂ, -1 < z.re → z.re < 2 → ‖full u z‖ ≤ bound * Real.exp (b * ‖z‖^2)) ∧
        ∀ z : ℂ, z.re = -1 → z ≠ -1 →
          (N:ℂ)^(z/2) * adjointGammaFactor k z * full u z =
            ε * ((N:ℂ)^((1-z)/2) * adjointGammaFactor k (1-z) * full u (1-z)))
    (R : ℕ → ι → ℂ → ℂ)
    (_rows : ∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      (∃ mr : MeromorphicAt (R k i) 1, mr.order = ((-1:ℤ) : WithTop ℤ)) ∧
      (∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
        R k i z = harmonicTensorRankin E (n₀ k) (α₀ k i) (pol k i) z)),
    (∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      harmonicResidueMV E η ξ s H α₀ η₁ Q m μ k i (pol k i) (harmonicCompletedGerm F) (R k i)) →
    let Z := fun (_ : ℕ) i => G (tw i) (1/2)
    (∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ᶠ n in atTop, positive n →
      lo * K n ≤ ((ρ n).card : ℝ) ∧ ((ρ n).card : ℝ) ≤ hi * K n) ∧
    (∀ h₀ : ℝ → ℝ, Tendsto h₀ atTop atTop →
      harmonicEligibleDensity positive (1/4) ρ (harmonicFullEvent K (h₀ ∘ K) ρ Z)) ∧
    (∀ ε : ℝ, 0 < ε → harmonicLogDensity positive (1/4) ρ Z K ε) ∧
    ∀ q : ℝ, q < 1/4 → ∀ᶠ k in atTop, positive k →
      0 < (ρ k).card ∧ q * ((ρ k).card : ℝ) <
        (((ρ k).filter fun i => G (tw i) (1/2) ≠ 0).card : ℝ)) := by
  intro c K phase positive
  obtain ⟨ρ,tw,f₀,U,original,ht,iu,cont,mem,mul,diag,hw,classes,selected,negative,est⟩ :=
    harmonic_image_residue E η Y₀ x H D Q hh₀ hK t r hr χ hs fc V inter sep exh fell irr bls
      N hN support γ e d compat ν ρ₀ μ₀ mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ η₁ m μ hm₁ hμ spec ram
      prod principal ind bern dim model
  refine ⟨ρ,tw,f₀,U,original,ht,iu,cont,mem,mul,diag,hw,classes,selected,negative,?_⟩
  intro G fe
  refine ⟨fun k hk i hi => (negative k i hi).2.2 _ (fe k i hi) hk,?_⟩
  intro mult K₀ fld nf alg
  obtain ⟨T,modulus,supp,placesEq,depth,X,one,finish⟩ := est mult G K₀
  refine ⟨T,modulus,supp,placesEq,depth,X,one,?_⟩
  intro Λ analytic cusp central cond family full A ha series tz criterion pol other places cost
    lifts witness parameters regular R rows globalLaw
  obtain ⟨mz,pole,zeta⟩ := harmonic_completed_germ F
  obtain ⟨size,threshold,power⟩ := finish (Λ:=Λ) analytic cusp central cond family full A ha
    series tz criterion pol other places cost lifts witness parameters regular
    (harmonicCompletedGerm F) mz pole zeta R rows globalLaw
  intro Z
  refine ⟨size,threshold,power,?_⟩
  intro q hq
  obtain ⟨lo,hi,hlo,_,bounds⟩ := size
  have lower := (power 1 zero_lt_one).2.2 (1/4-q) (sub_pos.mpr hq)
  filter_upwards [bounds,lower,hK.eventually (eventually_gt_atTop 0)] with k hk hl hp
  intro pos
  have hn := (mul_pos hlo hp).trans_le (hk pos).1
  have h := hl pos
  rw [sub_sub_cancel] at h
  exact ⟨by exact_mod_cast hn,(lt_div_iff₀ hn).mp h⟩

end QuadraticTwists.Hilbert.Hecke
