import HilbertTTClassMeasure
import HilbertTTIdeleMellin
import HilbertTTRadialTransform
import HilbertUnfold

/-! §26, v1 lines 5910–5922. Unfold the nonzero dual orbit on idèle
classes, disintegrate with the norm-one measure, then evaluate using
the full idèle Mellin product. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Filter Topology Real
open scoped Classical ENNReal
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel mixedUnitCountable
  mixedIdeleMeas mixedIdeleBorel mixedTorusAction mixedTorusVAdd finiteGroupTop
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "I" => Ideal (𝓞 F)
local notation "A" => AdeleRing (𝓞 F) F
local notation "U" => (AdeleRing (𝓞 F) F)ˣ
local notation "Y" => mellinClass F
local notation "G" => Additive Fˣ
local notation "q" => (fun y : U => (y : Y))
local notation "r" => Units.map (RingHom.toMonoidHom (algebraMap F A))

def ttDualOrbit (f : U → ℂ) (y : Y) : ℂ :=
  ∑' g : G, f (g +ᵥ y.out)

omit [IsTotallyReal F] in
theorem tt_dual_orbit (f : U → ℂ) (x : U) :
    ttDualOrbit f (q x) = ∑' g : G, f (g +ᵥ x) := by
  have he : q x = q (q x).out := (Quotient.out_eq _).symm
  obtain ⟨a,ha⟩ := QuotientGroup.eq.mp he
  have eq : (q x).out = Additive.ofMul a +ᵥ x := by
    change _ = r a * x
    rw [show r a = x⁻¹ * (q x).out from ha,mul_comm,mul_inv_cancel_left]
  unfold ttDualOrbit
  simp_rw [eq,← add_vadd]
  exact (Equiv.addRight (Additive.ofMul a)).tsum_eq (fun g : G => f (g +ᵥ x))

variable [Countable F] (μ : Measure (AdeleRing (𝓞 F) F)ˣ) [μ.IsHaarMeasure]
    {u : Set (AdeleRing (𝓞 F) F)ˣ} (hu : IsAddFundamentalDomain (Additive Fˣ) u μ)

include hu in
theorem tt_dual_unfold (f : U → ℂ) (hf : Measurable f) (s : ℂ)
    (hi : Integrable (fun y => f y * (mellinNorm y:ℂ)^(1+s)) μ) :
    let H := fun y : Y => ttDualOrbit f y * (mellinClassNorm (F:=F) y:ℂ)^(1+s)
    Integrable H ((μ.restrict u).map q) ∧
    (∫ y, H y ∂(μ.restrict u).map q) = ∫ y, f y * (mellinNorm y:ℂ)^(1+s) ∂μ := by
  intro H
  letI : Countable Fˣ := Function.Injective.countable
    ((fun _ _ h => Units.ext h) : Function.Injective (Units.val : Fˣ → F))
  letI : Countable G := (Additive.toMul : G ≃ Fˣ).injective.countable
  letI : MeasurableSpace G := ⊤
  have mp (g : G) : MeasurePreserving (fun y : U => g +ᵥ y) μ μ :=
    measurePreserving_mul_left μ (r g.toMul)
  letI : MeasurableConstVAdd G U := ⟨fun g => (mp g).measurable⟩
  letI : MeasurableVAdd G U := ⟨fun _ => measurable_of_countable _⟩
  letI : VAddInvariantMeasure G U μ :=
    ⟨fun g s h => (mp g).measure_preimage h.nullMeasurableSet⟩
  let W := fun y : U => f y * (mellinNorm y:ℂ)^(1+s)
  have eq (x : U) : H (q x) = ∑' g : G, W (g +ᵥ x) := by
    unfold H
    rw [tt_dual_orbit,← tsum_mul_right]
    exact tsum_congr fun g => congrArg (fun z : Y => f (g +ᵥ x) *
      (mellinClassNorm (F:=F) z:ℂ)^(1+s)) (tt_class_vadd g x).symm
  have hH : Measurable H := by
    refine QuotientGroup.measurable_from_quotient.mpr ?_
    change Measurable (fun x : U => H (q x))
    simp_rw [eq]
    have hm := mixed_mellin_norm_continuous (F:=F)
    have hw : Measurable W := by unfold W; fun_prop
    exact tsum_meas _ (fun g => hw.comp (mp g).measurable)
  rw [integrable_map_measure hH.aestronglyMeasurable QuotientGroup.measurable_coe.aemeasurable,
    integral_map QuotientGroup.measurable_coe.aemeasurable hH.aestronglyMeasurable]
  change Integrable (fun x : U => H (q x)) (μ.restrict u) ∧ (∫ x in u, H (q x) ∂μ) = _
  simp_rw [eq]
  refine ⟨?_,unfold_free hu hi⟩
  have hj (g : G) : Integrable (fun x => W (g +ᵥ x)) (μ.restrict u) :=
    (((mp g).integrable_comp hi.aestronglyMeasurable).mpr hi).integrableOn
  refine absolute_series _ hj ?_
  have hs : Summable (fun g : G => (∫⁻ x in u, ‖W (g +ᵥ x)‖ₑ ∂μ).toReal) :=
    ENNReal.summable_toReal (by
      rw [← hu.lintegral_eq_tsum'' (fun x => ‖W x‖ₑ)]
      exact hi.hasFiniteIntegral.ne)
  exact hs.congr (fun g => (integral_norm_eq_lintegral_enorm (hj g).aestronglyMeasurable).symm)

def ttDualProfile (f : U → ℂ) (y : Y) :=
  ttDualOrbit f y * (mellinClassNorm (F:=F) y:ℂ)

include hu in
theorem tt_dual_mellin (compact : IsCompact {y : Y | mellinClassNorm (F:=F) y = 1})
    (f : U → ℂ) (hf : Measurable f) (s : ℂ)
    (hi : Integrable (fun y => f y * (mellinNorm y:ℂ)^(1+s)) μ) :
    HasMellin (ttClassAverage μ u (ttDualProfile f)) s
      (∫ y, f y * (mellinNorm y:ℂ)^(1+s) ∂μ) := by
  letI := tt_fibre_finite μ hu compact
  let H := fun y : Y => ttDualOrbit f y * (mellinClassNorm (F:=F) y:ℂ)^(1+s)
  obtain ⟨hH,he⟩ := tt_dual_unfold μ hu f hf s hi
  have hp := tt_log_disintegration μ hu
  have hc := (hp.integrable_comp hH.aestronglyMeasurable).mpr hH
  let g := fun t : ℝ => ∫ x, H (ttLogClass (t,x)) ∂ttClassFibre μ u
  have hg : Integrable g := hc.integral_prod_left
  have hz : log '' Set.Ioi (0:ℝ) = Set.univ :=
    Set.eq_univ_of_forall fun t => ⟨exp t,exp_pos _,log_exp _⟩
  have ht := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun x (hx : 0 < x) => (hasDerivAt_log hx.ne').hasDerivWithinAt) log_injOn_pos g
  rw [hz,integrableOn_univ] at ht
  have eq (x : ℝ) (hx : 0 < x) :
      |x⁻¹| • g (log x) = (x:ℂ)^(s-1) • ttClassAverage μ u (ttDualProfile f) x := by
    have hne : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    unfold g ttClassAverage
    rw [abs_of_pos (inv_pos.mpr hx),Complex.real_smul,Complex.ofReal_inv,
      smul_eq_mul,← integral_const_mul,← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [tt_fibre_ae μ u] with y hy
    have hn : mellinClassNorm (F:=F) (ttLogClass (log x,y)) = x := by
      change mellinNorm (ttLogScalar (log x) * y) = x
      rw [mellinNorm_mul,hy,mul_one,ttLogScalar,tt_radial_scalar_norm,exp_log hx]
    unfold H ttDualProfile
    rw [hn,Complex.cpow_add _ _ hne,Complex.cpow_sub _ _ hne,Complex.cpow_one]
    field_simp
    ring
  constructor
  · exact (ht.mp hg).congr_fun eq measurableSet_Ioi
  rw [← he,tt_class_radial μ hu compact _ hH]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by
    simpa only [abs_of_pos (inv_pos.mpr (show 0 < x from hx)),Complex.real_smul,Complex.ofReal_inv]
      using (eq x hx).symm
variable (E : Finset (FinitePlace F))
  (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure]
  (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
  (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)

include mass cover in
omit [Countable F] [IsTotallyReal F] in
theorem tt_dual_finite (a : I) (i j : Bool) (w : P) :
    Measurable (ttFiniteIntegrand E L ν a i j (-1) w) := by
  unfold ttFiniteIntegrand
  simp only [add_neg_cancel,Complex.cpow_zero,mul_one]
  by_cases hw : w ∈ E
  · simp only [dif_pos hw]
    let N := L w hw
    have hl : IsLocallyConstant (originalAt w N) :=
      N.B.smooth.1.comp_continuous (IsHomeomorph.homeomorph N.H.e N.homeo).continuous
    obtain ⟨_,hf,hc⟩ := tt_singular_average w (ν w) _ hl (original_regular w N).2 j i
    exact (tt_bad_fourier_data w _ hf hc).1.measurable
  have h := mixed_trace_exact w
  rw [mixed_different_support E cover w hw] at h
  have hm : ((ν w).map Units.val) (unitShell w) = 1 := by
    rw [Measure.map_apply (mixed_unit_embedding (fieldAt w)).measurable
      (show MeasurableSet (unitShell w) from
        (isClosed_eq continuous_norm continuous_const).measurableSet)]
    exact mass w
  have inv := mixed_field_dilation ν w
  simp only [dif_neg hw]
  simp_rw [fun z => (tt_triangular_average w _ inv hm j i (localExponent a w) z).2]
  change Measurable (ttUpperFourier w ((ν w).map Units.val) (mixedTraceChar w) (localExponent a w))
  rw [funext (tt_upper_fourier w _ inv hm h (conductor_character w h).1 (localExponent a w))]
  refine Measurable.mul (Finset.measurable_sum _ fun k _ => ?_) measurable_const
  exact Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
    measurable_const measurable_const

include mass cover in
theorem tt_dual_measurable {a : I} (ha : a ≠ 0) (n l : V → ℕ) (hl : ∀ v, 2 ≤ l v)
    (i j : Bool) : Measurable (ttHTProduct E L ν a n l i j) := by
  letI : Countable P := finite_places_countable F
  obtain ⟨B,hB⟩ := tt_finite_unit_tail E L ν mass cover ha i j (-1)
  unfold ttHTProduct ttIdeleWeight
  refine Measurable.mul ?_ (Finset.measurable_prod _ fun v _ => ?_)
  · let H := fun (T : Finset P) (y : U) =>
      ∏ w ∈ B ∪ T, ttFiniteIntegrand E L ν a i j (-1) w (mellinFiniteUnit w y)
    have hm (T : Finset P) : Measurable (H T) := by
      refine Finset.measurable_prod _ fun w _ => ?_
      have hw : Continuous (mellinFiniteUnit w) := by
        apply Continuous.units_map (finiteAxisCoord w).toMonoidHom
        exact (continuous_apply w.maximalIdeal).comp (RestrictedProduct.continuous_coe.comp
          (continuous_snd : Continuous (fun z : A => z.2)))
      exact (tt_dual_finite E L ν mass cover a i j w).comp (Units.continuous_val.comp hw).measurable
    apply measurable_of_tendsto_metrizable' (f:=H) (u:=atTop) hm
    rw [tendsto_pi_nhds]
    intro y
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (mellinNorm_support y).toFinset] with T ht
    refine finprod_eq_prod_of_mulSupport_subset _ ?_
    intro w hw
    by_contra he
    have ht' : ‖(mellinFiniteUnit w y).val‖ = 1 := by
      by_contra h
      exact he (mem_union.mpr (.inr (ht (by rw [Set.Finite.mem_toFinset]; exact h))))
    exact hw (hB w (fun h => he (mem_union.mpr (.inl h))) _ ht')
  · have hr : Continuous (mellinRealUnit v) := by
      apply Continuous.units_map (realAxisCoord v).toMonoidHom
      exact (continuous_apply v).comp upper_proj_continuous
    exact (continuous_const.mul ((tt_radial_axis_continuous _ (hl v) true).comp
      (continuous_const.mul (Units.continuous_val.comp hr)))).measurable

local notation "Af" => IsDedekindDomain.FiniteAdeleRing (𝓞 F) F

omit [μ.IsHaarMeasure] in
theorem tt_dual_fibre (u : Set U) (l : V → ℕ) (ε : V → ℝ) (g : Af → ℂ)
    (x : ℝ) (hx : 0 < x) :
    ttClassAverage μ u (ttDualProfile (fun y => ttRadialTest true l ε g y.val)) x =
      ∫ y, ttRadialFibre l ε g (x,y) ∂ttClassFibre μ u := by
  refine integral_congr_ae ?_
  filter_upwards [tt_fibre_ae μ u] with y hy
  rw [tt_radial_fibre_eq l ε g x hx]
  have hs : ttLogScalar (F:=F) (log x) = ttRadialScalar (F:=F) (ttRadialRoot (F:=F) x hx) := by
    unfold ttLogScalar
    congr 2
    exact exp_log hx
  have hn : mellinClassNorm (F:=F) (ttLogClass (log x,y)) = x := by
    change mellinNorm (ttLogScalar (log x) * y) = x
    rw [mellinNorm_mul,hy,mul_one,hs,tt_radial_scalar_norm]
  rw [ttDualProfile,hn,ttLogClass,tt_dual_orbit,hs,mul_comm]
  exact congrArg ((x:ℂ) * ·) ((Additive.toMul : G ≃ Fˣ).tsum_eq
    (fun b : Fˣ => ttRadialTest true l ε g
      (algebraMap F A (b:F) * (ttRadialScalar (F:=F) (ttRadialRoot (F:=F) x hx) * y).val)))

include hu in
theorem tt_dual_window (compact : IsCompact {y : Y | mellinClassNorm (F:=F) y = 1})
    (f : U → ℂ) (hf : Measurable f)
    (hi : Integrable (fun y => f y * (mellinNorm y:ℂ)^(1+(1:ℂ))) μ)
    {T : ℝ} (hT : 1 ≤ T) :
    IntegrableOn (ttDualProfile f) (ttTorusWindow T) ((μ.restrict u).map q) ∧
    (∫ y in ttTorusWindow T, ttDualProfile f y ∂(μ.restrict u).map q) =
      ttRadialCut (ttClassAverage μ u (ttDualProfile f)) T := by
  suffices h : IntegrableOn (ttDualProfile f) (ttTorusWindow T) ((μ.restrict u).map q) from
    ⟨h,tt_class_cut μ hu compact hT _ h⟩
  let N := mellinClassNorm (F:=F)
  let m := ((μ.restrict u).map q).restrict (ttTorusWindow T)
  have ht := zero_lt_one.trans_le hT
  have hv : ∀ᵐ y ∂m, T⁻¹ ≤ N y := (ae_restrict_mem (tt_torus_measurable T)).mono fun _ h => h.1
  have hm : Measurable (fun y => (N y:ℂ)⁻¹) :=
    (Complex.continuous_ofReal.measurable.comp mixed_class_norm_measurable).inv
  have hb : ∀ᵐ y ∂m, ‖(N y:ℂ)⁻¹‖ ≤ T := by
    filter_upwards [hv] with y hy
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ((inv_pos.mpr ht).trans_le hy)]
    exact (inv_le_comm₀ ((inv_pos.mpr ht).trans_le hy) ht).mpr hy
  refine (((tt_dual_unfold μ hu f hf 1 hi).1.restrict).bdd_mul'
    hm.aestronglyMeasurable hb).congr ?_
  filter_upwards [hv] with y hy
  have hn : (N y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ((inv_pos.mpr ht).trans_le hy).ne'
  change (N y:ℂ)⁻¹ * (ttDualOrbit f y * (N y:ℂ)^(1+(1:ℂ))) = ttDualOrbit f y * (N y:ℂ)
  rw [Complex.cpow_add _ _ hn,Complex.cpow_one]
  field_simp
  ring

variable (ρ : Measure ℝˣ) [ρ.IsHaarMeasure]
  (hm : μ (mixedIdeleStd F) = (∏ _v : InfinitePlace F, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
  (hρ : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
  {X : ℝ} {a : Ideal (𝓞 F)}

def ttOrbitAverage (u : Set U) (a : I) (n l : V → ℕ) (i j : Bool) :=
  ttClassAverage μ u (ttDualProfile (ttHTProduct E L ν a n l i j))

include hu mass cover hm hρ in
theorem tt_orbit_mellin (compact : IsCompact {y : Y | mellinClassNorm (F:=F) y = 1})
    (ha : a ∈ awayIdeals (mixedPrimeSet E) X)
    (n l : V → ℕ) (hl : ∀ v, 2 ≤ l v) (i j : Bool) (s : ℂ) (hs : 0 < s.re) :
    HasMellin (ttOrbitAverage μ E L ν u a n l i j) s
      (ttDeletedZeta (F:=F) ∅ (1+s) * ttGammaMellin n l (if i then archPhase n else 1) s *
       ttDivisorMellin (mixedPrimeSet E) X a s *
       ttBadMellin E (ttExceptionalQuotient E mixedTraceChar L ν false) i j s) := by
  obtain ⟨hi,he⟩ := tt_idele_mellin E L ν mass cover ρ μ hm hρ ha n l hl i j s hs
  rw [← he]
  exact tt_dual_mellin μ hu compact _ (tt_dual_measurable E L ν mass cover
    ((awayIdeals_mem _).mp ha).1 n l hl i j) s hi

include hu mass cover hm hρ in
theorem tt_orbit_factorization (compact : IsCompact {y : Y | mellinClassNorm (F:=F) y = 1})
    (ha : a ∈ awayIdeals (mixedPrimeSet E) X)
    (n l : V → ℕ) (hl : ∀ v, 2 ≤ l v) (Z : ℂ → ℂ)
    (hz : ∀ᶠ x : ℝ in 𝓝[>] 0, Z x = x * ttDeletedZeta (F:=F) ∅ (1+x)) :
    ttRadialFactorization E (ttExceptionalQuotient E mixedTraceChar L ν false) Z n l X a
      (ttOrbitAverage μ E L ν u a n l) := by
  apply tt_idele_radial E L ν mass cover ρ μ hm hρ ha n l hl Z _ hz
  intro i j
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hs : 0 < (x:ℂ).re := hx
  exact (tt_dual_mellin μ hu compact _ (tt_dual_measurable E L ν mass cover
    ((awayIdeals_mem _).mp ha).1 n l hl i j) x
    (tt_idele_mellin E L ν mass cover ρ μ hm hρ ha n l hl i j x hs).1).2


theorem tt_orbit_real (h : ℕ) (hh : 2 ≤ h) (i j : Bool) (x : ℝˣ) :
    ttHTReal (2*h-1) h i j x =
      (ttRadialFactor h i * ttRadialGamma h) *
        ttRadialAxis true h ((if j then -1 else 1)*(x:ℝ)) := by
  have hd : (↑((h-1).factorial):ℂ) = Complex.Gamma (h:ℂ) := by
    rw [← Complex.Gamma_nat_eq_factorial,← Nat.cast_succ,show (h-1).succ=h by omega]
  rw [ttHTReal,ttGammaMass,ttRadialFactor,ttRealMass,ttRadialGamma,hd,freq,
    show 2*h-1+1 = 2*h by omega]
  push_cast
  ring

def ttOrbitTensor (a : I) (l : V → ℕ) (i j : Bool) (z : Af) :=
  (∏ᶠ w : P, ttFiniteIntegrand E L ν a i j (-1) w (z w.maximalIdeal)) *
  (∏ v, ttRadialFactor (l v) i) * ∏ v, ttRadialGamma (l v)

omit [Countable F] [∀ w, (ν w).IsHaarMeasure] in
theorem tt_orbit_test (a : I) (l : V → ℕ) (hl : ∀ v, 2 ≤ l v) (i j : Bool) :
    ttHTProduct E L ν a (fun v => 2*l v-1) l i j =
      fun y => ttRadialTest true l (fun _ => if j then -1 else 1)
        (ttOrbitTensor E L ν a l i j) y.val := by
  funext y
  unfold ttHTProduct ttIdeleWeight ttRadialTest ttOrbitTensor
  simp_rw [fun v => tt_orbit_real (l v) (hl v) i j (mellinRealUnit v y)]
  rw [prod_mul_distrib,prod_mul_distrib,← mul_assoc,← mul_assoc]
  rfl

omit [μ.IsHaarMeasure] [∀ w, (ν w).IsHaarMeasure] in
theorem tt_orbit_fibre (u : Set U) (a : I) (l : V → ℕ) (hl : ∀ v, 2 ≤ l v)
    (i j : Bool) (x : ℝ) (hx : 0 < x) :
    ttOrbitAverage μ E L ν u a (fun v => 2*l v-1) l i j x =
      ∫ y, ttRadialFibre l (fun _ => if j then -1 else 1)
        (ttOrbitTensor E L ν a l i j) (x,y) ∂ttClassFibre μ u := by
  rw [ttOrbitAverage,tt_orbit_test E L ν a l hl i j]
  exact tt_dual_fibre μ u _ _ _ x hx

include hu mass cover hm hρ in
theorem tt_orbit_radial_factorization
    (compact : IsCompact {y : Y | mellinClassNorm (F:=F) y = 1})
    (ha : a ∈ awayIdeals (mixedPrimeSet E) X)
    (l : V → ℕ) (hl : ∀ v, 2 ≤ l v) (Z : ℂ → ℂ)
    (hz : ∀ᶠ x : ℝ in 𝓝[>] 0, Z x = x * ttDeletedZeta (F:=F) ∅ (1+x)) :
    ttRadialFactorization E (ttExceptionalQuotient E mixedTraceChar L ν false)
      Z (fun v => 2*l v-1) l X a (fun i j x =>
        ∫ y, ttRadialFibre l (fun _ => if j then -1 else 1)
          (ttOrbitTensor E L ν a l i j) (x,y) ∂ttClassFibre μ u) := by
  intro i j
  filter_upwards [tt_orbit_factorization μ hu E L ν mass cover ρ hm hρ compact ha
    (fun v => 2*l v-1) l hl Z hz i j] with t ht
  refine Eq.trans ?_ ht
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  dsimp only
  rw [tt_orbit_fibre μ E L ν u a l hl i j x hx]

include hu mass cover hm hρ in
theorem tt_orbit_radial_window
    (compact : IsCompact {y : Y | mellinClassNorm (F:=F) y = 1})
    (ha : a ∈ awayIdeals (mixedPrimeSet E) X)
    (l : V → ℕ) (hl : ∀ v, 2 ≤ l v) (i j : Bool) {T : ℝ} (hT : 1 ≤ T) :
    let H := ttDualProfile (ttHTProduct E L ν a (fun v => 2*l v-1) l i j)
    IntegrableOn H (ttTorusWindow T) ((μ.restrict u).map q) ∧
      (∫ y in ttTorusWindow T, H y ∂(μ.restrict u).map q) =
        ttRadialCut (fun x => ∫ y, ttRadialFibre l (fun _ => if j then -1 else 1)
          (ttOrbitTensor E L ν a l i j) (x,y) ∂ttClassFibre μ u) T := by
  intro H
  let n := fun v => 2*l v-1
  have hi := (tt_idele_mellin E L ν mass cover ρ μ hm hρ ha n l hl i j 1 (by simp)).1
  obtain ⟨hj,hk⟩ := tt_dual_window μ hu compact _ (tt_dual_measurable E L ν mass cover
    ((awayIdeals_mem _).mp ha).1 n l hl i j) hi hT
  refine ⟨hj,hk.trans ?_⟩
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  exact congrArg ((x:ℂ)⁻¹ * ·) (tt_orbit_fibre μ E L ν u a l hl i j x
    ((inv_pos.mpr (zero_lt_one.trans_le hT)).trans hx.1))

end QuadraticTwists.Hilbert.Hecke
