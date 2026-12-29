import HilbertMixedEulerContinuation
import Mathlib.Analysis.Calculus.ParametricIntegral
import HilbertMixedCentralEstimate
import HilbertMixedHaarExistence
import HilbertMixedCylinderOpen

/-! §25, lines 5663–5767. A measurable exhaustion of the actual
idèle-class domain. Compactness of the norm-one class group is the
standard global input (Tate's thesis, §4). The Haar bound is independent
of the chosen fundamental domain and of the index of the band. For a continuous vector with two-sided rapid decay,
these bounds allow differentiation of the Mellin period on every disk
of radius one. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Filter Topology Real
open scoped Classical ENNReal Pointwise
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
attribute [local instance] mixedIdeleMeas mixedIdeleBorel mixedTorusAction mixedTorusVAdd
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 150000

theorem mixed_mellin_norm_continuous : Continuous (mellinNorm (F:=F)) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  let T := (mellinNorm_support y).toFinset
  have hy : y ∈ mixedCylinder T := by
    intro w hw
    by_contra e
    exact hw ((mellinNorm_support y).mem_toFinset.mpr e)
  have hc (w : P) : Continuous (fun z : Aˣ => ‖finiteAxisCoord w z.val‖) := by
    have hf : Continuous (fun z : A => z.2 w.maximalIdeal) :=
      (continuous_apply _).comp (RestrictedProduct.continuous_coe.comp continuous_snd)
    exact (hf.comp Units.continuous_val).norm
  have hr (v : V) : Continuous (fun z : Aˣ => ‖realAxisCoord v z.val‖) :=
    (((continuous_apply v).comp upper_proj_continuous).comp Units.continuous_val).norm
  have h := (continuous_finset_prod univ (fun j _ => hr j)).mul
    (continuous_finset_prod T (fun w _ => hc w))
  refine h.continuousAt.congr ?_
  filter_upwards [(mixed_cylinder_open T).mem_nhds hy] with z hz
  unfold mellinNorm
  exact congrArg (_ * ·) (finprod_eq_prod_of_mulSupport_subset _
    (s:=T) (fun w hw => Classical.byContradiction fun hn => hw (hz w hn))).symm

theorem mixed_class_norm_measurable :
    Measurable (mellinClassNorm (F:=F)) :=
  QuotientGroup.measurable_from_quotient.mpr mixed_mellin_norm_continuous.measurable

theorem mixed_log_section (v : V) :
    ∃ a : ℝ → Aˣ, Continuous a ∧ ∀ t, mellinNorm (a t) = exp t := by
  let f := fun (t : ℝ) (j : V) => if j = v then exp t else 1
  let z : ℝ → A := fun t => (fun j => (archCoord j).symm (f t j),1)
  have hz (t : ℝ) : z t * z (-t) = 1 := by
    refine Prod.ext (funext fun j => ?_) (one_mul _)
    change (archCoord j).symm (f t j) * (archCoord j).symm (f (-t) j) = 1
    rw [← map_mul]
    by_cases hj : j = v
    · simp [f,hj,← exp_add]
    · simp [f,hj]
  have hc : Continuous z := by
    refine Continuous.prodMk (continuous_pi fun j => ?_) continuous_const
    have h : Continuous (fun t => f t j) := by
      by_cases hj : j = v
      · simpa only [f,if_pos hj] using continuous_exp
      · simp only [f,if_neg hj]; exact continuous_const
    exact (InfinitePlace.Completion.isometryEquivRealOfIsReal
      (IsTotallyReal.isReal j)).symm.continuous.comp h
  let a : ℝ → Aˣ := fun t => ⟨z t,z (-t),hz t,(mul_comm _ _).trans (hz t)⟩
  refine ⟨a,Units.continuous_iff.mpr ⟨hc,hc.comp continuous_neg⟩,?_⟩
  intro t
  have hf (w : P) : ‖finiteAxisCoord w (a t).val‖ = 1 := by
    change ‖(1 : fieldAt w)‖ = 1
    exact norm_one
  have hr (j : V) : realAxisCoord j (a t).val = f t j := (archCoord j).apply_symm_apply _
  simp only [mellinNorm,hf,finprod_one,mul_one,hr]
  rw [prod_eq_single v]
  · simp [f,Real.norm_eq_abs,abs_of_pos (exp_pos t)]
  · intro j _ hj
    simp [f,hj]
  · simp

variable [Countable F]

omit [IsTotallyReal F] [Countable F] in
theorem mixed_class_compact_lift {S : Set (mellinClass F)} (hS : IsCompact S) :
    ∃ C : Set Aˣ, IsCompact C ∧ S ⊆ (fun y : Aˣ => (y : mellinClass F)) '' C := by
  letI := adelic_local F
  letI : T2Space A := by
    unfold AdeleRing InfiniteAdeleRing IsDedekindDomain.FiniteAdeleRing
    infer_instance
  letI : LocallyCompactSpace Aˣ := (mixed_units_closed (M:=A)).locallyCompactSpace
  let q := fun y : Aˣ => (y : mellinClass F)
  have ho : IsOpenMap q := QuotientGroup.isOpenMap_coe
  choose D hD hd using fun x : Aˣ => exists_compact_mem_nhds x
  obtain ⟨T,hT⟩ := hS.elim_finite_subcover (fun x => q '' interior (D x))
    (fun x => ho _ isOpen_interior) (by
      intro y _
      obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
      exact Set.mem_iUnion.mpr ⟨x,x,mem_interior_iff_mem_nhds.mpr (hd x),rfl⟩)
  refine ⟨⋃ x ∈ T, D x,T.finite_toSet.isCompact_biUnion (fun x _ => hD x),?_⟩
  intro y hy
  obtain ⟨x,hx,z,hz,rfl⟩ := Set.mem_iUnion₂.mp (hT hy)
  exact ⟨z,Set.mem_iUnion₂.mpr ⟨x,hx,interior_subset hz⟩,rfl⟩

omit [IsTotallyReal F] in
theorem mixed_class_cover_mass (ξ : Measure Aˣ) [ξ.IsHaarMeasure]
    {u : Set Aˣ} (hu : IsAddFundamentalDomain (Additive Fˣ) u ξ)
    (B : Set (mellinClass F)) (hb : MeasurableSet B) (C : Set Aˣ)
    (cover : B ⊆ (fun y : Aˣ => (y : mellinClass F)) '' C) :
    (ξ.restrict u).map (fun y : Aˣ => (y : mellinClass F)) B ≤ ξ C := by
  letI : Countable Fˣ := Function.Injective.countable
    ((fun _ _ e => Units.ext e) : Function.Injective (Units.val : Fˣ → F))
  letI : Countable (Additive Fˣ) := (Additive.toMul : Additive Fˣ ≃ Fˣ).injective.countable
  letI : MeasurableSpace (Additive Fˣ) := ⊤
  letI : MeasurableMul Aˣ := by
    constructor
    · intro x; exact (continuous_const.mul continuous_id).measurable
    · intro x; exact (continuous_id.mul continuous_const).measurable
  let r := Units.map (algebraMap F A).toMonoidHom
  letI : MeasurableConstVAdd (Additive Fˣ) Aˣ :=
    ⟨fun g => (measurePreserving_mul_left ξ (r g.toMul)).measurable⟩
  letI : MeasurableVAdd (Additive Fˣ) Aˣ := ⟨fun _ => measurable_of_countable _⟩
  letI : VAddInvariantMeasure (Additive Fˣ) Aˣ ξ :=
    ⟨fun g s _ => measure_preimage_mul ξ (r g.toMul) s⟩
  rw [Measure.map_apply QuotientGroup.measurable_coe hb,
    Measure.restrict_apply (QuotientGroup.measurable_coe hb),hu.measure_eq_tsum C]
  letI : VAdd (Additive Fˣ) (Set Aˣ) := Set.vaddSet
  refine le_trans (measure_mono ?_) (measure_iUnion_le (fun g : Additive Fˣ => (g +ᵥ C) ∩ u))
  rintro x ⟨hx,hu'⟩
  obtain ⟨y,hy,hxy⟩ := cover hx
  obtain ⟨a,ha⟩ := QuotientGroup.eq.mp hxy
  refine Set.mem_iUnion.mpr ⟨Additive.ofMul a,⟨y,hy,?_⟩,hu'⟩
  change r a * y = x
  rw [show r a = y⁻¹ * x from ha,mul_comm,mul_inv_cancel_left]

omit [Countable F] in
theorem mixed_log_strip_lift (v : V)
    (compact : IsCompact {y : mellinClass F | mellinClassNorm (F:=F) y = 1}) :
    ∃ C : Set Aˣ, IsCompact C ∧ ∀ t : ℝ, ∃ z : Aˣ,
      {y : mellinClass F | |log (mellinClassNorm (F:=F) y) - t| ≤ 1} ⊆
      (fun x : Aˣ => (x : mellinClass F)) '' ((fun x => z * x) ⁻¹' C) := by
  obtain ⟨a,ha,hn⟩ := mixed_log_section v
  obtain ⟨D,hD,hd⟩ := mixed_class_compact_lift compact
  refine ⟨((fun u => (a u)⁻¹) '' Set.Icc (-1) 1) * D, (isCompact_Icc.image ha.inv).mul hD,?_⟩
  intro t
  refine ⟨a (-t),?_⟩
  intro y hy
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
  let s := log (mellinNorm x)
  have hxy : |s-t| ≤ 1 := hy
  let p := a (-(s-t)) * (a (-t) * x)
  have hp : mellinNorm p = 1 := by
    unfold p
    rw [mellinNorm_mul,mellinNorm_mul,hn,hn,← mul_assoc,← exp_add,
      show -(s-t) + -t = -s by ring,exp_neg,show exp s = mellinNorm x from
        exp_log (mellinNorm_pos x),inv_mul_cancel₀ (mellinNorm_pos x).ne']
  obtain ⟨d,hd',ed⟩ := hd (show (p : mellinClass F) ∈ _ from hp)
  obtain ⟨b,hb⟩ := QuotientGroup.eq.mp ed.symm
  let r := Units.map (algebraMap F A).toMonoidHom b
  have eq : p * r = d := by rw [show r = p⁻¹*d from hb,mul_inv_cancel_left]
  have hraw : a (-t) * (x*r) ∈ ((fun u => (a u)⁻¹) '' Set.Icc (-1) 1) * D := by
    have hs : -(s-t) ∈ Set.Icc (-1:ℝ) 1 := abs_le.mp (by rwa [abs_neg])
    refine ⟨_,⟨_,hs,rfl⟩,d,hd',?_⟩
    rw [← eq]
    unfold p
    simp only [mul_assoc,inv_mul_cancel_left]
  refine ⟨x*r,hraw,?_⟩
  symm
  apply QuotientGroup.eq.mpr
  exact ⟨b,show r = x⁻¹ * (x*r) by rw [inv_mul_cancel_left]⟩

def mixedNormBand (k : ℕ) : Set (mellinClass F) :=
  {y | |log (mellinClassNorm (F:=F) y)| ∈ Set.Ico (k:ℝ) ((k:ℝ)+1)}

theorem mixed_mellin_bands (v : V)
    (compact : IsCompact {y : mellinClass F | mellinClassNorm (F:=F) y = 1})
    (ξ : Measure Aˣ) [ξ.IsHaarMeasure] :
    (⋃ k, mixedNormBand (F:=F) k) = Set.univ ∧
    (∀ k, MeasurableSet (mixedNormBand (F:=F) k)) ∧
    ∃ M : ℝ, ∀ u, IsAddFundamentalDomain (Additive Fˣ) u ξ → ∀ k,
      (ξ.restrict u).map (fun y : Aˣ => (y : mellinClass F)) (mixedNormBand k) ≤
        ENNReal.ofReal M := by
  have hm := (mixed_class_norm_measurable (F:=F)).log
  obtain ⟨C,hc,h⟩ := mixed_log_strip_lift v compact
  refine ⟨?_,fun k => measurableSet_Ico.preimage (continuous_abs.measurable.comp hm),
    ⟨(ξ C + ξ C).toReal,?_⟩⟩
  · refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr ?_
    let x := |log (mellinClassNorm (F:=F) y)|
    exact ⟨⌊x⌋₊,Nat.floor_le (abs_nonneg _),Nat.lt_floor_add_one _⟩
  intro u hu k
  let dm := (ξ.restrict u).map (fun y : Aˣ => (y : mellinClass F))
  let H := fun t => {y : mellinClass F | |log (mellinClassNorm (F:=F) y) - t| ≤ 1}
  have bound (t : ℝ) : dm (H t) ≤ ξ C := by
    obtain ⟨z,hz⟩ := h t
    letI : MeasurableMul Aˣ :=
      ⟨fun _ => (continuous_const.mul continuous_id).measurable,
        fun _ => (continuous_id.mul continuous_const).measurable⟩
    exact (mixed_class_cover_mass ξ hu (H t) (measurableSet_le
      (continuous_abs.measurable.comp (hm.sub measurable_const)) measurable_const) _ hz).trans_eq (measure_preimage_mul ξ z C)
  rw [ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr
    ⟨hc.measure_lt_top.ne,hc.measure_lt_top.ne⟩)]
  refine le_trans (measure_mono ?_) ((measure_union_le (μ:=dm) (H k) (H (-(k:ℝ)))).trans
    (add_le_add (bound _) (bound _)))
  intro y hy
  let t := log (mellinClassNorm (F:=F) y)
  change (k:ℝ) ≤ |t| ∧ |t| < k+1 at hy
  change |t-k| ≤ 1 ∨ |t- -(k:ℝ)| ≤ 1
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht] at hy
    exact Or.inl (abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [abs_of_nonpos ht] at hy
  exact Or.inr (abs_le.mpr ⟨by linarith,by linarith⟩)

omit [Countable F] in
theorem mixed_band_decay (k : ℕ) (y : mellinClass F) (hy : y ∈ mixedNormBand k) :
    exp (-|log (mellinClassNorm (F:=F) y)|) ≤ (1/2:ℝ)^k := by
  refine (exp_le_exp.mpr (neg_le_neg hy.1)).trans ?_
  rw [show -(k:ℝ) = (k:ℝ) * (-1) by ring,exp_nat_mul]
  apply pow_le_pow_left₀ (exp_pos _).le
  rw [exp_neg,one_div]
  exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp 1])

theorem mixed_mellin_regular (v : V)
    (compact : IsCompact {y : mellinClass F | mellinClassNorm (F:=F) y = 1})
    (ξ : Measure Aˣ) [ξ.IsHaarMeasure] (u : Set Aˣ)
    (hu : IsAddFundamentalDomain (Additive Fˣ) u ξ)
    (φ : TraceQuotient F → ℂ) :
    let dm := (ξ.restrict u).map (fun y : Aˣ => (y : mellinClass F))
    let f := fun y => φ (mellinPoint (F:=F) y)
    AEStronglyMeasurable f dm →
    (∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ y,
      ‖f y‖ ≤ C * exp (-R * |log (mellinClassNorm (F:=F) y)|)) →
    Differentiable ℂ (mellinPeriod dm φ) ∧
    ∃ M D : ℝ, (⋃ k, mixedNormBand (F:=F) k) = Set.univ ∧
      (∀ k, MeasurableSet (mixedNormBand (F:=F) k)) ∧ 0 ≤ D ∧
      (∀ k, dm (mixedNormBand k) ≤ ENNReal.ofReal M) ∧
      ∀ k, ∀ y ∈ mixedNormBand (F:=F) k, ‖f y‖ ≤ D * (1/2:ℝ)^k := by
  intro dm f hf rapid
  let t := fun y => log (mellinClassNorm (F:=F) y)
  have ht : Measurable t := mixed_class_norm_measurable.log
  obtain ⟨cover,meas,M,hM⟩ := mixed_mellin_bands v compact ξ
  have vol := hM u hu
  refine ⟨?_,?_⟩
  case refine_2 =>
    obtain ⟨D,hd,bound⟩ := rapid 1 one_pos
    refine ⟨M,D,cover,meas,hd,vol,fun k y hy => (bound y).trans ?_⟩
    rw [neg_one_mul]
    exact mul_le_mul_of_nonneg_left (mixed_band_decay k y hy) hd
  let b := fun y => exp (-|t y|)
  have hb : Integrable b dm := by
    have hm : Measurable b := continuous_exp.measurable.comp
      (continuous_abs.measurable.comp ht).neg
    have h := kl_band_integrable dm (fun y => (b y : ℂ))
      (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable
      mixedNormBand cover meas M 1 zero_le_one vol (by
        intro k y hy
        rw [one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
        exact mixed_band_decay k y hy)
    simpa only [Complex.ofReal_re] using h.re
  let g := fun (z : ℂ) y => f y * Complex.exp ((t y : ℂ) * z)
  have he : mellinPeriod dm φ = fun z => ∫ y, g z y ∂dm := by
    funext z
    refine integral_congr_ae (.of_forall fun y => ?_)
    have hp := mellinClassNorm_pos (F:=F) y
    change f y * (mellinClassNorm (F:=F) y : ℂ)^z = g z y
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),← Complex.ofReal_log hp.le]
  rw [he]
  intro z
  obtain ⟨C,hc,bound⟩ := rapid (‖z‖+3) (by positivity)
  have ctrl (w : ℂ) (hw : w ∈ Metric.ball z 1) (y : mellinClass F) :
      ‖g w y‖ * exp |t y| ≤ C * b y := by
    have hn : ‖w‖ ≤ ‖z‖ + 1 := by
      have h' := norm_add_le (w-z) z
      rw [sub_add_cancel] at h'
      rw [Metric.mem_ball,dist_eq_norm] at hw
      linarith
    have hwr : t y * w.re ≤ |t y| * (‖z‖ + 1) :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm w).trans hn) (abs_nonneg _))
    dsimp only [g,b]
    rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    have hy : ‖f y‖ ≤ C * exp (-(‖z‖+3) * |t y|) := bound y
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hy
      (exp_pos _).le) (exp_pos _).le).trans ?_
    rw [mul_assoc,mul_assoc,← exp_add,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hc
  have ht' : Measurable (fun y => (t y : ℂ)) := Complex.continuous_ofReal.measurable.comp ht
  have mg (w : ℂ) : AEStronglyMeasurable (g w) dm :=
    hf.mul (Complex.continuous_exp.measurable.comp (ht'.mul measurable_const)).aestronglyMeasurable
  have hi : Integrable (g z) dm := by
    refine (hb.const_mul C).mono' (mg z) (.of_forall fun y => ?_)
    exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_exp_iff.mpr (abs_nonneg _))).trans
      (ctrl z (Metric.mem_ball_self one_pos) y)
  let g' := fun (w : ℂ) y => g w y * (t y : ℂ)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=g) (F':=g') one_pos
    (.of_forall mg) hi ((mg z).mul ht'.aestronglyMeasurable) ?_ (hb.const_mul C) ?_).2.differentiableAt
  · filter_upwards with y
    intro w hw
    dsimp only [g']
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp |t y|] :
      |t y| ≤ exp |t y|) (norm_nonneg _)).trans (ctrl w hw y)
  filter_upwards with y
  intro w _
  have h := (((hasDerivAt_id' w).const_mul (t y : ℂ)).cexp.const_mul (f y))
  simpa only [g',g,mul_one,mul_assoc] using h

theorem mixed_diagonal_continuous {K : Type} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] : Continuous (fun x : Kˣ => localClass (mellinUnit x)) := by
  have hv : Continuous (fun x : Kˣ => (mellinUnit x).val) := by
    change Continuous (fun x : Kˣ => (!![x.val,0;0,1] : LocalMat K))
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [continuous_const,Units.continuous_val]
  have he (x : Kˣ) : (mellinUnit x)⁻¹ = mellinUnit x⁻¹ := by
    symm
    apply eq_inv_of_mul_eq_one_right
    rw [← mellinUnit_mul,mul_inv_cancel,mixed_mellin_one]
  have hc : Continuous (mellinUnit (K:=K)) := by
    refine Units.continuous_iff.mpr ⟨hv,?_⟩
    simpa only [he,Function.comp_def] using hv.comp (continuous_inv (G:=Kˣ))
  exact QuotientGroup.continuous_mk.comp hc

open scoped Filter
omit [Countable F] [IsTotallyReal F] in
theorem mixed_mellin_finite_continuous : Continuous (mellinFinite (F:=F)) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  let T := (mellinNorm_support y).toFinset
  let S : Set P := (T : Set P)ᶜ
  have hS : cofinite ≤ 𝓟 S := by
    rw [le_principal_iff,mem_cofinite]
    simp [S]
  have hy : y ∈ mixedCylinder T := by
    intro w hw
    by_contra e
    exact hw ((mellinNorm_support y).mem_toFinset.mpr e)
  have unit (x : mixedCylinder T) (w : P) (hw : w ∈ S) :
      (mellinFinite x.val) w ∈ unitAt w := by
    have hn : ‖(mellinFiniteUnit w x.val).val‖ = 1 := x.property w hw
    refine ⟨mellinUnit (mellinFiniteUnit w x.val),⟨?_,?_⟩,rfl⟩
    · change ∀ i j, ‖(!![(mellinFiniteUnit w x.val).val,0;0,1] : LocalMat (fieldAt w)) i j‖ ≤ 1
      intro i j
      fin_cases i <;> fin_cases j <;> simp [hn]
    change ‖(!![(mellinFiniteUnit w x.val).val,0;0,1] : LocalMat (fieldAt w)).det‖ = 1
    simp [Matrix.det_fin_two,hn]
  let m : mixedCylinder T → RestrictedProduct (fun w : P => LocalPGL (fieldAt w)) unitAt (𝓟 S) :=
    fun x => ⟨fun w => (mellinFinite x.val) w,eventually_principal.mpr (unit x)⟩
  have hc : Continuous m := by
    refine RestrictedProduct.continuous_rng_of_principal.mpr (continuous_pi fun w => ?_)
    have hw : Continuous (mellinFiniteUnit w) := by
      apply Continuous.units_map (finiteAxisCoord w).toMonoidHom
      exact (continuous_apply w.maximalIdeal).comp (RestrictedProduct.continuous_coe.comp
        (continuous_snd : Continuous (fun z : A => z.2)))
    exact mixed_diagonal_continuous.comp (hw.comp continuous_subtype_val)
  have h : ContinuousOn (mellinFinite (F:=F)) (mixedCylinder T) :=
    continuousOn_iff_continuous_restrict.mpr ((RestrictedProduct.continuous_inclusion hS).comp hc)
  exact h.continuousAt ((mixed_cylinder_open T).mem_nhds hy)

attribute [local instance] finiteGroupTop
theorem mixed_mellin_measurable (φ : TraceQuotient F → ℂ) (hφ : Continuous φ) :
    Measurable (fun y => φ (mellinPoint (F:=F) y)) := by
  have hc : Continuous (mellinRepresentative (F:=F)) := by
    refine Continuous.prodMk mixed_mellin_finite_continuous (continuous_pi fun j => ?_)
    have hr : Continuous (mellinRealUnit j) := by
      apply Continuous.units_map (realAxisCoord j).toMonoidHom
      exact (continuous_apply j).comp upper_proj_continuous
    exact mixed_diagonal_continuous.comp hr
  exact QuotientGroup.measurable_from_quotient.mpr
    (hφ.comp ((leftProjection_cont _).comp hc)).measurable


omit [Countable F] in
theorem mixed_log_decay (f : mellinClass F → ℂ)
    (rapid : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y,
      let t := mellinClassNorm (F:=F) y
      ‖f y‖ * (max t t⁻¹)^N ≤ C) :
    ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ y,
      ‖f y‖ ≤ C * exp (-R * |log (mellinClassNorm (F:=F) y)|) := by
  intro R _
  obtain ⟨N,hN⟩ := exists_nat_gt R
  obtain ⟨C,hc,h⟩ := rapid N
  refine ⟨C,hc,fun y => ?_⟩
  let t := mellinClassNorm (F:=F) y
  have hp := mellinClassNorm_pos (F:=F) y
  have e : exp |log t| = max t t⁻¹ := by
    rw [abs_eq_max_neg,exp_monotone.map_max,exp_neg,exp_log hp]
  rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hN.le (abs_nonneg _))) (norm_nonneg _)) ?_
  rw [exp_nat_mul,e]
  exact h y

attribute [local instance] adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
  hHaar

theorem mixed_rapid_to_central (v : V)
    (compact : IsCompact {y : mellinClass F | mellinClassNorm (F:=F) y = 1})
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ)
    [∀ w, (ν w).IsHaarMeasure] (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (ξ : Measure Aˣ) [ξ.IsHaarMeasure] (u : Set Aˣ)
    (hu : IsAddFundamentalDomain (Additive Fˣ) u ξ)
    (μ : Measure A) (s : Set A) (E : Finset P)
    (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (σ : ∀ w (hw : w ∈ E), (L w hw).D.Ω)
    (n : V → ℕ) (α : P → ℂˣ) (ha : ∀ w ∉ E, ‖(α w : ℂ)‖ = 1)
    (φ : TraceQuotient F → ℂ) (hφ : Continuous φ)
    (Lfin : ℂ → ℂ) (hf : Differentiable ℂ Lfin) (ray : MixedEulerRay E α Lfin)
    (W : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : V → RealPGL → ℂ)
    (shell : ∀ w (hw : w ∈ E) y (hy : y ≠ 0), W w (shiftAt w y hy) =
      whittakerAt w (L w hw) (σ w hw) ((L w hw).h (σ w hw)) y)
    (profile : ∀ j y hy, R j (mellinDiag y hy) = lowestWhittaker ((n j+1)/2) y)
    (tables : ∀ w ∉ E, MixedSphericalTable w (W w) (α w))
    (rapid : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y : mellinClass F,
      let t := mellinClassNorm (F:=F) y
      ‖φ (mellinPoint (F:=F) y)‖ * (max t t⁻¹)^N ≤ C) :
    let ψ := mixedDomainChar (F:=F) mixedTraceChar
    let dm := (ξ.restrict u).map (fun y : Aˣ => (y : mellinClass F))
    let ν₀ := fun w : {w : P // w ∉ E} => (ν w.val).map Units.val
    (∃ r : ℂ, ∀ g : TraceGroup F, whittakerAxis ψ μ s φ g =
      r * ((∏ᶠ w, W w (g.1 w)) * ∏ j, R j (g.2 j))) →
    (∃ C : ℝ, ∀ r : ℂ, (∀ g : TraceGroup F, whittakerAxis ψ μ s φ g =
      r * ((∏ᶠ w, W w (g.1 w)) * ∏ j, R j (g.2 j))) →
      ∀ z : ℂ, C < z.re →
        mellinPeriod dm φ (z - 1/2) = r * mellinProduct E mixedTraceChar L W R ν₀ (z - 1/2)) →
    MixedCentralInputs ν dm μ s E L σ n α φ Lfin := by
  intro ψ dm ν₀ factor unfoldPeriod
  obtain ⟨C,hC⟩ := unfoldPeriod
  have meas := (mixed_mellin_measurable φ hφ).aestronglyMeasurable (μ:=dm)
  obtain ⟨diff,M,D,bands⟩ := mixed_mellin_regular v compact ξ u hu φ meas (mixed_log_decay _ rapid)
  exact mixed_shell_to_central ν mass dm μ s E L σ n α φ Lfin ha
    ⟨W,R,1,C,mixedNormBand,M,D,shell,profile,tables,mixed_ray_product E α ha Lfin hf ray,
      diff,hf,hC,factor,meas,bands⟩

end QuadraticTwists.Hilbert.Hecke
