import HilbertTTRegularTruncation
import HilbertTTRadialLift

/-! §26, v1 lines 5910–5918. Disintegrate the quotient measure
against logarithmic Lebesgue measure by averaging the translates of
a strip of width one. Use the equal real scalar of HilbertTTRadialLift.
Compactness of norm-one classes is the global input of Tate's thesis
§4, as in HilbertMixedMellinBands. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Real
open scoped Classical ENNReal Pointwise
attribute [local instance] mixedIdeleMeas mixedIdeleBorel mixedTorusAction mixedTorusVAdd
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable finiteGroupTop
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "Y" => mellinClass F
local notation "A" => AdeleRing (𝓞 F) F
local notation "U" => (AdeleRing (𝓞 F) F)ˣ
local notation "G" => Additive Fˣ
local notation "V" => InfinitePlace F
local notation "d" => Fintype.card (InfinitePlace F)
local notation "q" => (fun y : U => (y : Y))
local notation "r" => Units.map (RingHom.toMonoidHom (algebraMap F A))

def ttLogScalar (t : ℝ) : U :=
  ttRadialScalar (ttRadialRoot (F:=F) (exp t) (exp_pos t))

def ttLogNorm (x : U) := log (mellinNorm x)

theorem tt_log_scalar (t : ℝ) : ttLogNorm (F:=F) (ttLogScalar t) = t := by
  rw [ttLogNorm,ttLogScalar,tt_radial_scalar_norm,log_exp]

theorem tt_log_mul (a x : U) :
    ttLogNorm (a*x) = ttLogNorm a + ttLogNorm x := by
  rw [ttLogNorm,mellinNorm_mul,log_mul (mellinNorm_pos a).ne' (mellinNorm_pos x).ne']
  rfl

theorem tt_log_add (s t : ℝ) :
    ttLogScalar (F:=F) (s+t) = ttLogScalar s * ttLogScalar t := by
  apply Units.ext
  refine Prod.ext (funext fun j => ?_) (one_mul _).symm
  change (archCoord j).symm (exp (s+t) ^ (1/(d:ℝ))) =
    (archCoord j).symm (exp s ^ (1/(d:ℝ))) * (archCoord j).symm (exp t ^ (1/(d:ℝ)))
  rw [exp_add,mul_rpow (exp_pos _).le (exp_pos _).le,map_mul]

theorem tt_log_continuous : Continuous (ttLogScalar (F:=F)) := by
  have hv : Continuous (fun t => (ttLogScalar (F:=F) t).val) := by
    refine Continuous.prodMk (continuous_pi fun j => ?_) continuous_const
    have hc : Continuous (fun t => exp t ^ (1/(d:ℝ))) :=
      continuous_exp.rpow_const (fun x => Or.inl (exp_pos x).ne')
    exact (InfinitePlace.Completion.isometryEquivRealOfIsReal
      (IsTotallyReal.isReal j)).symm.continuous.comp hc
  have hz : ttLogScalar (F:=F) 0 = 1 := by
    exact mul_left_cancel (show ttLogScalar (F:=F) 0 * ttLogScalar 0 = ttLogScalar 0 * 1
      by rw [← tt_log_add,add_zero,mul_one])
  have hi (t : ℝ) : (ttLogScalar (F:=F) t)⁻¹ = ttLogScalar (-t) := by
    exact inv_eq_of_mul_eq_one_right (by rw [← tt_log_add,add_neg_cancel,hz])
  refine Units.continuous_iff.mpr ⟨hv,?_⟩
  simp only [hi]
  exact hv.comp continuous_neg

omit [IsTotallyReal F] in
theorem tt_class_vadd (g : G) (x : U) : q (g +ᵥ x) = q x := by
  apply QuotientGroup.eq.mpr
  exact ⟨g.toMul⁻¹,by change r g.toMul⁻¹ = (r g.toMul * x)⁻¹ * x; rw [map_inv,mul_comm (r g.toMul),mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]⟩

variable [Countable F] (ξ : Measure (AdeleRing (𝓞 F) F)ˣ) [ξ.IsHaarMeasure]
    {u : Set (AdeleRing (𝓞 F) F)ˣ} (hu : IsAddFundamentalDomain (Additive Fˣ) u ξ)

include hu in
omit [IsTotallyReal F] in
theorem tt_class_move (b : U → U) (e : G ≃ G) (hp : MeasurePreserving b ξ ξ)
    (he : ∀ g x, b (e g +ᵥ x) = g +ᵥ b x) (B : Set U) (hb : MeasurableSet B)
    (hinv : ∀ g : G, ∀ x : U, (g +ᵥ x) ∈ B ↔ x ∈ B) :
    ξ.restrict u (b ⁻¹' B) = ξ.restrict u B := by
  letI : Countable Fˣ := Function.Injective.countable
    ((fun _ _ h => Units.ext h) : Function.Injective (Units.val : Fˣ → F))
  letI : Countable G := (Additive.toMul : G ≃ Fˣ).injective.countable
  letI : MeasurableSpace G := ⊤
  letI : MeasurableMul U := by
    constructor
    · intro x; exact (continuous_const.mul continuous_id).measurable
    · intro x; exact (continuous_id.mul continuous_const).measurable
  letI : MeasurableConstVAdd G U :=
    ⟨fun g => (measurePreserving_mul_left ξ (r g.toMul)).measurable⟩
  letI : MeasurableVAdd G U := ⟨fun _ => measurable_of_countable _⟩
  letI : VAddInvariantMeasure G U ξ :=
    ⟨fun g s _ => measure_preimage_mul ξ (r g.toMul) s⟩
  have ht : IsAddFundamentalDomain G (b ⁻¹' u) ξ :=
    hu.preimage_of_equiv hp.quasiMeasurePreserving e.bijective he
  have hi (g : G) : (fun x => g +ᵥ x) ⁻¹' (b ⁻¹' B) = b ⁻¹' B := by
    obtain ⟨g,rfl⟩ := e.surjective g
    exact Set.ext fun x => by simp only [Set.mem_preimage,he,hinv]
  rw [Measure.restrict_apply (hp.measurable hb),Measure.restrict_apply hb,
    hu.measure_set_eq ht (hp.measurable hb) hi,← Set.preimage_inter]
  exact hp.measure_preimage (hb.nullMeasurableSet.inter hu.nullMeasurableSet)

def ttUnitStrip : Set U := ttLogNorm ⁻¹' Set.Ico (0:ℝ) 1

def ttClassFibre (u : Set U) : Measure U :=
  ((ξ.restrict u).restrict ttUnitStrip).map (fun x => ttLogScalar (-ttLogNorm x) * x)

omit [Countable F] in
theorem tt_strip_meas : MeasurableSet (ttUnitStrip (F:=F)) :=
  measurableSet_Ico.preimage mixed_mellin_norm_continuous.measurable.log

omit [ξ.IsHaarMeasure] in
theorem tt_fibre_ae (u : Set U) :
    ∀ᵐ y ∂ttClassFibre ξ u, mellinNorm y = 1 := by
  letI := tt_idele_countable (F:=F)
  have hc : Measurable (fun x : U => ttLogScalar (-ttLogNorm x) * x) :=
    (tt_log_continuous.measurable.comp mixed_mellin_norm_continuous.measurable.log.neg).mul measurable_id
  rw [ttClassFibre,ae_map_iff hc.aemeasurable
    (measurableSet_eq_fun mixed_mellin_norm_continuous.measurable measurable_const)]
  exact ae_of_all _ fun x => by
    rw [mellinNorm_mul,ttLogScalar,tt_radial_scalar_norm,exp_neg,ttLogNorm,
      exp_log (mellinNorm_pos x),inv_mul_cancel₀ (mellinNorm_pos x).ne']

include hu in
theorem tt_fibre_finite (compact : IsCompact {y : Y | mellinClassNorm (F:=F) y = 1}) :
    IsFiniteMeasure (ttClassFibre ξ u) := by
  obtain ⟨_,hm,B,hb⟩ := mixed_mellin_bands (Classical.arbitrary V) compact ξ
  have h := hb u hu 0
  rw [Measure.map_apply QuotientGroup.measurable_coe (hm _)] at h
  constructor
  letI := tt_idele_countable (F:=F)
  have hc : Measurable (fun x : U => ttLogScalar (-ttLogNorm x) * x) :=
    (tt_log_continuous.measurable.comp mixed_mellin_norm_continuous.measurable.log.neg).mul measurable_id
  unfold ttClassFibre
  rw [Measure.map_apply hc MeasurableSet.univ]
  rw [Set.preimage_univ,Measure.restrict_apply_univ]
  refine lt_of_le_of_lt (measure_mono ?_) (lt_of_le_of_lt h ENNReal.ofReal_lt_top)
  intro x hx
  change (0:ℝ) ≤ ttLogNorm x ∧ ttLogNorm x < 1 at hx
  change |ttLogNorm x| ∈ Set.Ico (↑(0:ℕ):ℝ) (↑(0:ℕ)+1)
  simpa [abs_of_nonneg hx.1] using hx

include hu in
theorem tt_strip_slide (t : ℝ) (B : Set Y) (hb : MeasurableSet B) :
    (ξ.restrict u).restrict ttUnitStrip ((fun x => q (ttLogScalar t * x)) ⁻¹' B) =
      ξ.restrict u ((q ⁻¹' B) ∩ {x : U | ttLogNorm x - t ∈ Set.Ico (0:ℝ) 1}) := by
  let L := fun x : U => ttLogScalar t * x
  have hp := measurePreserving_mul_left ξ (ttLogScalar (F:=F) t)
  let C := (q ⁻¹' B) ∩ {x : U | ttLogNorm x - t ∈ Set.Ico (0:ℝ) 1}
  have hc : MeasurableSet C := (QuotientGroup.measurable_coe hb).inter
    (measurableSet_Ico.preimage (mixed_mellin_norm_continuous.measurable.log.sub measurable_const))
  have hi (g : G) (x : U) : (g +ᵥ x) ∈ C ↔ x ∈ C := by
    have he : ttLogNorm (g +ᵥ x) = ttLogNorm x :=
      congrArg (fun y => log (mellinClassNorm (F:=F) y)) (tt_class_vadd g x)
    simp only [C,Set.mem_inter_iff,Set.mem_preimage,Set.mem_setOf_eq,tt_class_vadd,he]
  have hpre : MeasurableSet ((fun x : U => q (ttLogScalar t * x)) ⁻¹' B) := hp.measurable (QuotientGroup.measurable_coe hb)
  rw [Measure.restrict_apply hpre]
  refine Eq.trans (congrArg (ξ.restrict u) ?_) (tt_class_move ξ hu L (Equiv.refl G) hp ?_ C hc hi)
  · ext x
    simp only [L,C,Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_preimage,ttUnitStrip,
      tt_log_mul,tt_log_scalar,add_sub_cancel_left]
  intro g x
  exact mul_left_comm _ _ _

def ttLogClass (p : ℝ × U) : Y := q (ttLogScalar p.1 * p.2)

theorem tt_log_class_meas : Measurable (ttLogClass (F:=F)) := by
  letI := tt_idele_countable (F:=F)
  exact QuotientGroup.measurable_coe.comp
    ((tt_log_continuous.measurable.comp measurable_fst).mul measurable_snd)

include hu in
theorem tt_log_disintegration :
    MeasurePreserving (ttLogClass (F:=F))
      (volume.prod (ttClassFibre ξ u)) ((ξ.restrict u).map q) := by
  letI := mixed_idele_sigma_finite ξ
  letI := tt_idele_countable (F:=F)
  let ν := ξ.restrict u
  let σ := ν.restrict ttUnitStrip
  let a := fun x : U => ttLogScalar (-ttLogNorm x) * x
  have ha : Measurable a :=
    (tt_log_continuous.measurable.comp mixed_mellin_norm_continuous.measurable.log.neg).mul measurable_id
  have h := tt_log_class_meas (F:=F)
  refine ⟨h,?_⟩
  ext1 B hb
  let C := ttLogClass (F:=F) ⁻¹' B
  have hc : MeasurableSet C := h hb
  have hs : (volume.prod (σ.map a)) C = (volume.prod σ) C := by
    have hh : volume.prod (σ.map a) = ((volume : Measure ℝ).prod σ).map (Prod.map id a) := by
      simpa only [Measure.map_id] using Measure.map_prod_map (volume : Measure ℝ) σ measurable_id ha
    rw [hh,Measure.map_apply (measurable_id.prodMap ha) hc,
      Measure.prod_apply_symm ((measurable_id.prodMap ha) hc),Measure.prod_apply_symm hc]
    refine lintegral_congr fun x => ?_
    have eq : (fun t : ℝ => (t,x)) ⁻¹' (Prod.map id a ⁻¹' C) =
        (fun t : ℝ => t + -ttLogNorm x) ⁻¹' ((fun t : ℝ => (t,x)) ⁻¹' C) := by
      ext t
      simp only [Set.mem_preimage,C,ttLogClass,Prod.map_apply,id_eq,a,tt_log_add,mul_assoc]
    rw [eq,measure_preimage_add_right]
  let W := {p : ℝ × U | q p.2 ∈ B ∧ ttLogNorm p.2 - p.1 ∈ Set.Ico (0:ℝ) 1}
  have hw : MeasurableSet W := ((QuotientGroup.measurable_coe.comp measurable_snd) hb).inter
    (measurableSet_Ico.preimage ((mixed_mellin_norm_continuous.measurable.log.comp
      measurable_snd).sub measurable_fst))
  have he : (volume.prod σ) C = (volume.prod ν) W := by
    rw [Measure.prod_apply hc,Measure.prod_apply hw]
    exact lintegral_congr fun t => tt_strip_slide ξ hu t B hb
  rw [Measure.map_apply h hb,Measure.map_apply QuotientGroup.measurable_coe hb]
  refine hs.trans (he.trans ?_)
  rw [Measure.prod_apply_symm hw]
  have hv (x : U) : volume ((fun t : ℝ => (t,x)) ⁻¹' W) =
      (q ⁻¹' B).indicator (fun _ => (1:ℝ≥0∞)) x := by
    by_cases hx : q x ∈ B
    · have eq : (fun t : ℝ => (t,x)) ⁻¹' W = Set.Ioc (ttLogNorm x - 1) (ttLogNorm x) := by
        ext t
        simp only [Set.mem_preimage,W,Set.mem_setOf_eq,hx,true_and,Set.mem_Ico,Set.mem_Ioc]
        constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
      rw [eq,Real.volume_Ioc,sub_sub_cancel,ENNReal.ofReal_one,Set.indicator_of_mem (show x ∈ q ⁻¹' B from hx)]
    have hnil : (fun t : ℝ => (t,x)) ⁻¹' W = ∅ := by ext t; exact iff_false_intro (fun h => hx h.1)
    rw [hnil,measure_empty,Set.indicator_of_not_mem (show x ∉ q ⁻¹' B from hx)]
  simp_rw [hv]
  rw [lintegral_indicator (QuotientGroup.measurable_coe hb),setLIntegral_one]

include hu in
theorem tt_window_mass (compact : IsCompact {y : Y | mellinClassNorm (F:=F) y = 1})
    {T : ℝ} (hT : 1 ≤ T) :
    (ξ.restrict u).map q (ttTorusWindow T) =
      ENNReal.ofReal (2 * log T) * ttClassFibre ξ u Set.univ := by
  letI := tt_fibre_finite ξ hu compact
  have hp := tt_log_disintegration ξ hu
  have ht := zero_lt_one.trans_le hT
  rw [← hp.map_eq,Measure.map_apply hp.measurable (tt_torus_measurable _),
    Measure.prod_apply_symm (hp.measurable (tt_torus_measurable _))]
  have h : ∀ᵐ x ∂ttClassFibre ξ u,
      volume ((fun t : ℝ => (t,x)) ⁻¹' (ttLogClass ⁻¹' ttTorusWindow T)) =
        ENNReal.ofReal (2 * log T) := by
    filter_upwards [tt_fibre_ae ξ u] with x hx
    have eq : (fun t : ℝ => (t,x)) ⁻¹' (ttLogClass ⁻¹' ttTorusWindow T) =
        Set.Icc (-log T) (log T) := by
      ext t
      change T⁻¹ ≤ mellinNorm (ttLogScalar t * x) ∧ mellinNorm (ttLogScalar t * x) ≤ T ↔ _
      rw [mellinNorm_mul,hx,mul_one,ttLogScalar,tt_radial_scalar_norm,
        ← log_le_iff_le_exp (inv_pos.mpr ht),← le_log_iff_exp_le ht,log_inv]
      rfl
    rw [eq,Real.volume_Icc,sub_neg_eq_add,two_mul]
  exact (lintegral_congr_ae h).trans (lintegral_const _)

include hu in
theorem tt_class_inv :
    MeasurePreserving Inv.inv ((ξ.restrict u).map q) ((ξ.restrict u).map q) := by
  letI := adelic_local F
  letI := tt_idele_countable (F:=F)
  letI : T2Space A := by
    unfold AdeleRing InfiniteAdeleRing IsDedekindDomain.FiniteAdeleRing
    infer_instance
  letI : LocallyCompactSpace U := (mixed_units_closed (M:=A)).locallyCompactSpace
  have hi : Measurable (Inv.inv : Y → Y) :=
    QuotientGroup.measurable_from_quotient.mpr (QuotientGroup.measurable_coe.comp measurable_inv)
  refine ⟨hi,?_⟩
  ext1 B hb
  rw [Measure.map_apply hi hb,Measure.map_apply QuotientGroup.measurable_coe (hi hb),
    Measure.map_apply QuotientGroup.measurable_coe hb]
  refine tt_class_move ξ hu Inv.inv (Equiv.neg G) (Measure.measurePreserving_inv ξ) ?_ _
    (QuotientGroup.measurable_coe hb) ?_
  · intro g x
    change (r (g.toMul⁻¹) * x)⁻¹ = r g.toMul * x⁻¹
    rw [map_inv,mul_inv_rev,inv_inv,mul_comm]
  intro g x
  simp only [Set.mem_preimage,tt_class_vadd]

omit [Countable F] in
theorem tt_window_inv (T : ℝ) :
    (Inv.inv : Y → Y) ⁻¹' ttTorusWindow T = ttTorusWindow T := by
  ext y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
  have he : mellinNorm (x⁻¹) = (mellinNorm x)⁻¹ := by
    apply mul_right_cancel₀ (mellinNorm_pos x).ne'
    rw [inv_mul_cancel₀ (mellinNorm_pos x).ne']
    rw [← mellinNorm_mul,inv_mul_cancel]
    simpa using mellinNorm_rational (F:=F) 1
  change T⁻¹ ≤ mellinNorm (x⁻¹) ∧ mellinNorm (x⁻¹) ≤ T ↔
    T⁻¹ ≤ mellinNorm x ∧ mellinNorm x ≤ T
  rw [he]
  by_cases ht : 0 < T
  · have hx := mellinNorm_pos x
    rw [inv_le_inv₀ ht hx,inv_le_comm₀ hx ht,and_comm]
  have h := (le_of_not_gt ht).trans_lt (mellinNorm_pos x)
  have h' := (le_of_not_gt ht).trans_lt (inv_pos.mpr (mellinNorm_pos x))
  simp [h.not_le,h'.not_le]


def ttClassAverage (u : Set U) (f : Y → ℂ) (z : ℝ) :=
  ∫ x, f (ttLogClass (log z,x)) ∂ttClassFibre ξ u

include hu in
theorem tt_class_radial (compact : IsCompact {y : Y | mellinClassNorm (F:=F) y = 1})
    (f : Y → ℂ) (hf : Integrable f ((ξ.restrict u).map q)) :
    (∫ y, f y ∂(ξ.restrict u).map q) =
      ∫ z in Set.Ioi (0:ℝ), (z : ℂ)⁻¹ * ttClassAverage ξ u f z := by
  letI := tt_fibre_finite ξ hu compact
  have hp := tt_log_disintegration ξ hu
  have hi := (hp.integrable_comp hf.aestronglyMeasurable).mpr hf
  have he : (∫ y, f y ∂(ξ.restrict u).map q) =
      ∫ p, f (ttLogClass p) ∂volume.prod (ttClassFibre ξ u) := by
    rw [← hp.map_eq] at hf ⊢
    exact integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable
  change Integrable (fun p => f (ttLogClass p)) (volume.prod (ttClassFibre ξ u)) at hi
  rw [he,integral_prod _ hi]
  let g := fun t : ℝ => ∫ x, f (ttLogClass (t,x)) ∂ttClassFibre ξ u
  have hz : log '' Set.Ioi (0:ℝ) = Set.univ :=
    Set.eq_univ_of_forall fun t => ⟨exp t,exp_pos _,log_exp _⟩
  have hc := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x (hx : 0 < x) => (hasDerivAt_log hx.ne').hasDerivWithinAt) log_injOn_pos g
  rw [hz,setIntegral_univ] at hc
  refine hc.trans (setIntegral_congr_fun measurableSet_Ioi ?_)
  intro z hz
  change 0 < z at hz
  dsimp only
  rw [abs_of_pos (inv_pos.mpr hz),Complex.real_smul,Complex.ofReal_inv]
  rfl

include hu in
theorem tt_class_cut (compact : IsCompact {y : Y | mellinClassNorm (F:=F) y = 1})
    {T : ℝ} (hT : 1 ≤ T) (f : Y → ℂ)
    (hf : IntegrableOn f (ttTorusWindow T) ((ξ.restrict u).map q)) :
    (∫ y in ttTorusWindow T, f y ∂(ξ.restrict u).map q) =
      ttRadialCut (ttClassAverage ξ u f) T := by
  have ht := zero_lt_one.trans_le hT
  have hm := tt_torus_measurable (F:=F) T
  have hc := tt_class_radial ξ hu compact _ ((integrable_indicator_iff hm).mpr hf)
  rw [integral_indicator hm] at hc
  have ha (z : ℝ) (hz : 0 < z) :
      (z:ℂ)⁻¹ * ttClassAverage ξ u ((ttTorusWindow T).indicator f) z =
      (Set.Icc T⁻¹ T).indicator (fun x : ℝ => (x:ℂ)⁻¹ * ttClassAverage ξ u f x) z := by
    have he : ∀ᵐ x ∂ttClassFibre ξ u, ttLogClass (log z,x) ∈ ttTorusWindow T ↔ z ∈ Set.Icc T⁻¹ T := by
      filter_upwards [tt_fibre_ae ξ u] with x hx
      change mellinNorm (ttLogScalar (log z) * x) ∈ Set.Icc T⁻¹ T ↔ _
      rw [mellinNorm_mul,hx,mul_one,ttLogScalar,tt_radial_scalar_norm,exp_log hz]
    by_cases h : z ∈ Set.Icc T⁻¹ T
    · rw [Set.indicator_of_mem h]
      refine congrArg ((z:ℂ)⁻¹ * ·) (integral_congr_ae ?_)
      filter_upwards [he] with x hx
      exact Set.indicator_of_mem (hx.mpr h) _
    rw [Set.indicator_of_not_mem h]
    have he' : ttClassAverage ξ u ((ttTorusWindow T).indicator f) z = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [he] with x hx
      exact Set.indicator_of_not_mem (mt hx.mp h) _
    rw [he',mul_zero]
  refine hc.trans ((setIntegral_congr_fun measurableSet_Ioi ha).trans ?_)
  have hs : Set.Icc T⁻¹ T ⊆ Set.Ioi 0 := fun _ hx => (inv_pos.mpr ht).trans_le hx.1
  rw [integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_left.mpr hs,integral_Icc_eq_integral_Ioc]
  rfl

include hu in
theorem tt_window_constant (compact : IsCompact {y : Y | mellinClassNorm (F:=F) y = 1})
    {T : ℝ} (hT : 1 ≤ T) (c : ℂ) :
    (∫ _ in ttTorusWindow T, c ∂(ξ.restrict u).map q) =
      (2 * log T * (ttClassFibre ξ u).real Set.univ) • c := by
  rw [setIntegral_const,Measure.real,tt_window_mass ξ hu compact hT,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (log_nonneg hT))]
  rfl

include hu in
theorem tt_fibre_invariant (b : U) (hb : mellinNorm b = 1) :
    MeasurePreserving (fun y : Y => q b * y) ((ttClassFibre ξ u).map q) ((ttClassFibre ξ u).map q) := by
  letI := tt_idele_countable (F:=F)
  let a := fun x : U => ttLogScalar (-ttLogNorm x) * x
  have ha : Measurable a :=
    (tt_log_continuous.measurable.comp mixed_mellin_norm_continuous.measurable.log.neg).mul measurable_id
  have hm : Measurable (fun y : Y => q b * y) :=
    QuotientGroup.measurable_from_quotient.mpr
      (QuotientGroup.measurable_coe.comp (measurePreserving_mul_left ξ b).measurable)
  refine ⟨hm,?_⟩
  ext1 B hB
  let C := (a ⁻¹' (q ⁻¹' B)) ∩ ttUnitStrip
  have hc : MeasurableSet C := (ha (QuotientGroup.measurable_coe hB)).inter tt_strip_meas
  have hi (g : G) (x : U) : (g +ᵥ x) ∈ C ↔ x ∈ C := by
    have he : ttLogNorm (g +ᵥ x) = ttLogNorm x :=
      congrArg (fun y => log (mellinClassNorm (F:=F) y)) (tt_class_vadd g x)
    have h : a (g +ᵥ x) = g +ᵥ a x := by
      unfold a
      rw [he]
      exact mul_left_comm _ _ _
    simp only [C,Set.mem_inter_iff,Set.mem_preimage,ttUnitStrip,h,tt_class_vadd,he]
  unfold ttClassFibre
  rw [Measure.map_apply hm hB,Measure.map_apply QuotientGroup.measurable_coe (hm hB),
    Measure.map_apply QuotientGroup.measurable_coe hB,Measure.map_apply ha (QuotientGroup.measurable_coe (hm hB)),
    Measure.map_apply ha (QuotientGroup.measurable_coe hB),Measure.restrict_apply (ha (QuotientGroup.measurable_coe (hm hB))),
    Measure.restrict_apply (ha (QuotientGroup.measurable_coe hB))]
  refine Eq.trans (congrArg (ξ.restrict u) ?_) (tt_class_move ξ hu (fun x => b*x) (Equiv.refl G)
    (measurePreserving_mul_left ξ b) (fun _ _ => mul_left_comm _ _ _) C hc hi)
  have ht (x : U) : ttLogNorm (b*x) = ttLogNorm x := by
    rw [tt_log_mul,show ttLogNorm b = 0 by rw [ttLogNorm,hb,log_one],zero_add]
  ext x
  have he : a (b*x) = b * a x := by
    unfold a
    rw [ht,mul_left_comm]
  simp only [C,Set.mem_inter_iff,Set.mem_preimage,ttUnitStrip,ht,he]
  rfl

include hu in
theorem tt_fibre_pos (compact : IsCompact {y : Y | mellinClassNorm (F:=F) y = 1}) : 0 < (ttClassFibre ξ u).map q Set.univ := by
  letI : Countable Fˣ := Function.Injective.countable
    ((fun _ _ h => Units.ext h) : Function.Injective (Units.val : Fˣ → F))
  letI : Countable G := (Additive.toMul : G ≃ Fˣ).injective.countable
  letI : VAddInvariantMeasure G U ξ :=
    ⟨fun g s _ => measure_preimage_mul ξ (r g.toMul) s⟩
  letI := tt_fibre_finite ξ hu compact
  have hp := tt_log_disintegration ξ hu
  have hh := congrArg (fun μ : Measure Y => μ Set.univ) hp.map_eq
  dsimp only at hh
  rw [Measure.map_apply hp.measurable MeasurableSet.univ,Set.preimage_univ,← Set.univ_prod_univ,Measure.prod_prod,
    Measure.map_apply QuotientGroup.measurable_coe MeasurableSet.univ,Set.preimage_univ,
    Measure.restrict_apply_univ] at hh
  rw [Measure.map_apply QuotientGroup.measurable_coe MeasurableSet.univ,Set.preimage_univ]
  apply pos_iff_ne_zero.mpr
  intro h
  rw [h,mul_zero] at hh
  exact hu.measure_ne_zero (NeZero.ne ξ) hh.symm

end QuadraticTwists.Hilbert.Hecke
