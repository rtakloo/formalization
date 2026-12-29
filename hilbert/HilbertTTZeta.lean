import HilbertTTTriangularProduct
import HilbertAdjointIdealSeries
import HilbertIdealLinearCount
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! §26, v1 lines 5950–5988. The full finite Euler product is the
Dirichlet series of nonzero integral ideals. The Euler argument adapts
the rectangular exhaustion in HilbertAdjointIdealSeries. Partial summation
uses the power-saving ideal count assumed in HilbertIdealMertensTrace
to compute both the residue and the
constant term without taking logarithms of any test value. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset IsDedekindDomain Filter Topology MeasureTheory
open scoped Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "I" => Ideal (𝓞 F)
local notation "D" => adjointAway (F:=F) ∅
local notation "N" => Ideal.absNorm

def ttIdealCount (F : Type) [Field F] [NumberField F] (x : ℝ) : ℝ :=
  (awayIdeals (F:=F) ∅ x).card

theorem tt_ideal_count_meas (F : Type) [Field F] [NumberField F] :
    Measurable (ttIdealCount F) := by
  apply Monotone.measurable
  intro x y h
  unfold ttIdealCount
  apply Nat.cast_le.mpr
  apply card_le_card
  intro b hb
  rw [awayIdeals_mem] at hb ⊢
  exact ⟨hb.1,hb.2.1.trans h,hb.2.2⟩

def ttCutSum (s : ℂ) (T : Finset D) (x : ℝ) : ℂ :=
  ∑ b ∈ T, (Set.Ici (N b.val:ℝ)).indicator (fun y : ℝ => (y:ℂ)^(-s-1)) x

theorem tt_cut_sum (s : ℂ) (T : Finset D) (x : ℝ) :
    ttCutSum s T x =
      (↑(((T.image Subtype.val) ∩ (awayIdeals (F:=F) ∅ x)).card) : ℂ) * (x:ℂ)^(-s-1) := by
  let U := T.filter (fun b => (N b.val:ℝ) ≤ x)
  have he : T.image Subtype.val ∩ awayIdeals (F:=F) ∅ x = U.image Subtype.val := by
    ext b
    rw [mem_inter,mem_image,awayIdeals_mem,mem_image]
    constructor
    · rintro ⟨⟨b,hb,rfl⟩,_,hx,_⟩
      exact ⟨b,mem_filter.mpr ⟨hb,hx⟩,rfl⟩
    rintro ⟨b,hb,rfl⟩
    obtain ⟨ht,hx⟩ := mem_filter.mp hb
    exact ⟨⟨b,ht,rfl⟩,b.property.1,hx,b.property.2⟩
  rw [he,card_image_of_injective _ Subtype.val_injective]
  unfold ttCutSum U
  simp [Set.indicator,← sum_filter]

theorem tt_cut_integral (s : ℂ) (hs : 1 < s.re) (T : Finset D) :
    IntegrableOn (ttCutSum s T) (Set.Ioi 1) ∧
    s * (∫ x in Set.Ioi (1:ℝ), ttCutSum s T x) = ∑ b ∈ T, (N b.val:ℂ)^(-s) := by
  let g := fun y : ℝ => (y:ℂ)^(-s-1)
  have he : (-s-1).re < -1 := by simp; linarith
  have hN (b : D) : 1 ≤ (N b.val:ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp b.property.1)
  have hi (b : D) (_ : b ∈ T) : IntegrableOn ((Set.Ici (N b.val:ℝ)).indicator g) (Set.Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt he zero_lt_one).indicator measurableSet_Ici
  refine ⟨integrable_finset_sum _ hi,?_⟩
  unfold ttCutSum
  rw [integral_finset_sum _ hi,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have h := hN b
  unfold g
  rw [← integral_Ici_eq_integral_Ioi,integral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici,Set.Ici_inter_Ici,max_eq_left h,
    integral_Ici_eq_integral_Ioi,integral_Ioi_cpow_of_lt he (zero_lt_one.trans_le h),
    sub_add_cancel,Complex.ofReal_natCast]
  have hn : s ≠ 0 := by intro e; simp [e] at hs; linarith
  field_simp

theorem tt_ideal_dirichlet [IsTotallyReal F]
    (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun b : D => (N b.val:ℂ)^(-s))
      (s * ∫ x in Set.Ioi (1:ℝ), (ttIdealCount F x:ℂ) * (x:ℂ)^(-s-1)) := by
  letI : Countable I := by
    apply Set.countable_univ_iff.mp
    refine (Set.countable_iUnion (fun n : ℕ => (show Set.Finite {b : I | N b ≤ n} from
      Ideal.finite_setOf_absNorm_le n).countable)).mono ?_
    exact fun b _ => Set.mem_iUnion.mpr ⟨N b,show N b ≤ N b from le_rfl⟩
  obtain ⟨C,hC,h⟩ := ideal_linear_count F
  unfold HasSum
  simp_rw [← (tt_cut_integral s hs _).2]
  apply tendsto_const_nhds.mul
  refine tendsto_integral_filter_of_dominated_convergence (l:=atTop (α:=Finset D))
    (μ:=volume.restrict (Set.Ioi (1:ℝ)))
    (f:=fun x : ℝ => (ttIdealCount F x:ℂ) * (x:ℂ)^(-s-1)) (F:=ttCutSum (F:=F) s)
    (fun x => C * x^(-s.re)) (Eventually.of_forall fun T =>
      (tt_cut_integral s hs T).1.aestronglyMeasurable) (Eventually.of_forall fun T => ?_)
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -s.re < -1) zero_lt_one).const_mul C) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 1 < x := hx
    have hx0 := zero_lt_one.trans hx'
    rw [tt_cut_sum,norm_mul,Complex.norm_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    refine le_trans (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr
      (card_le_card inter_subset_right)).trans (h x hx'.le)) (by positivity)) ?_
    rw [mul_assoc,show x * x^(-s-1).re = x^(-s.re) by
      conv_lhs => lhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx0]; congr 1; simp]
  · refine Eventually.of_forall fun x => ?_
    have hfin : ∃ T : Finset D, awayIdeals (F:=F) ∅ x ⊆ T.image Subtype.val := by
      let f : ↥(awayIdeals (F:=F) ∅ x) → D := fun b =>
        ⟨b.val,((awayIdeals_mem _).mp b.property).1,((awayIdeals_mem _).mp b.property).2.2⟩
      exact ⟨univ.image f,fun b hb => mem_image.mpr ⟨f ⟨b,hb⟩,mem_image_of_mem _ (mem_univ _),rfl⟩⟩
    obtain ⟨T,hT⟩ := hfin
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop T] with t ht
    rw [tt_cut_sum,inter_eq_right.mpr (hT.trans (image_mono _ ht)),ttIdealCount,Complex.ofReal_natCast]

theorem tt_ideal_euler [IsTotallyReal F]
    (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun b : D => (N b.val:ℂ)^(-s)) (ttDeletedZeta (F:=F) ∅ s) := by
  have he : ∀ w : P, w ∈ (∅ : Finset P) ↔ w.maximalIdeal.asIdeal ∈ (∅ : Set I) := by simp
  have hp : ∀ p ∈ (∅ : Set I), p ≠ ⊥ ∧ p.IsPrime := by simp
  let f := fun b : D => (N b.val:ℂ)^(-s)
  let g := fun w : {w : P // w ∉ (∅ : Finset P)} => (1-adjointPrimePower w.val s)⁻¹
  let T := fun Y : ℝ => univ.image (adjointPlace (X:=Y) ∅ he)
  have lim : Tendsto (fun Y => ∏ w ∈ T Y, g w) atTop (𝓝 (ttDeletedZeta (F:=F) ∅ s)) := by
    have hz : HasProd g (ttDeletedZeta (F:=F) ∅ s) := (tt_deleted_zeta (F:=F) ∅ s hs).2.1
    unfold HasProd at hz
    exact hz.comp
      (adjoint_places_exhaust ∅ he)
  have eq (Y : ℝ) (k : Places (∅ : Set I) Y → ℕ) :
      f (adjointIndex hp k) = ∏ q, (adjointPrimePower (goodPlace q) s)^(k q) := by
    let h : I → ℂ := fun b => (N b:ℂ)^(-s)
    have hm (u v : I) (_ : IsCoprime u v) : h (u*v) = h u * h v := by
      unfold h
      rw [map_mul,Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
    change h (idealIndex k) = _
    rw [hecke_index_product h (by simp [h]) hm]
    refine prod_congr rfl fun q _ => ?_
    have hq : (goodPlace q).maximalIdeal.asIdeal = q.val :=
      congrArg HeightOneSpectrum.asIdeal (FinitePlace.maximalIdeal_mk (goodPrime q))
    unfold h adjointPrimePower
    rw [hq,map_pow,Nat.cast_pow,← Complex.natCast_cpow_natCast_mul,Complex.cpow_nat_mul]
  have inner (Y : ℝ) : Tendsto (fun n => ∑ b ∈ adjointBox hp Y n, f b) atTop
      (𝓝 (∏ w ∈ T Y, g w)) := by
    unfold T
    rw [prod_image (adjoint_place_inj ∅ he).injOn]
    simp_rw [adjointBox,sum_image (adjoint_index_inj hp).injOn,eq,sum_prod_piFinset]
    apply tendsto_finset_prod
    intro q _
    exact (hasSum_geometric_of_norm_lt_one (adjoint_prime_decay (goodPlace q) s hs).2).tendsto_sum_nat
  have hf : Summable f := (tt_ideal_dirichlet (F:=F) s hs).summable
  suffices (∑' b, f b) = ttDeletedZeta (F:=F) ∅ s by rw [← this]; exact hf.hasSum
  apply tendsto_nhds_unique _ lim
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨t,ht⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hf.hasSum) _ (half_pos hε))
  filter_upwards [adjoint_box_exhaust hp t] with Y hY
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply le_of_tendsto ((inner Y).dist tendsto_const_nhds)
  filter_upwards [hY] with n hn
  exact (ht _ hn).le

def ttZetaIntegrand (F : Type) [Field F] [NumberField F] (κ : ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  (↑(ttIdealCount F x - κ*x) : ℂ) * (x:ℂ)^(-s-1)

def ttZetaError (F : Type) [Field F] [NumberField F] (κ : ℝ) (s : ℂ) : ℂ :=
  ∫ x in Set.Ioi (1:ℝ), ttZetaIntegrand F κ s x

def ttZetaRegular (F : Type) [Field F] [NumberField F] (κ : ℝ) (z : ℂ) : ℂ :=
  (1+z) * ((κ:ℂ) + z * ttZetaError F κ (1+z))

variable {κ C δ : ℝ} (hd : 0 < δ) (hc : 0 ≤ C)
  (count : ∀ Y : ℝ, 1 ≤ Y → |ttIdealCount F Y - κ*Y| ≤ C*Y^(1-δ))

theorem tt_zeta_meas (F : Type) [Field F] [NumberField F] (κ : ℝ) (s : ℂ) (hs : 0 < s.re) :
    AEStronglyMeasurable (ttZetaIntegrand F κ s) (volume.restrict (Set.Ioi 1)) := by
  have hm : Measurable (fun x => (↑(ttIdealCount F x - κ*x) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((tt_ideal_count_meas F).sub (measurable_const.mul measurable_id))
  exact hm.aestronglyMeasurable.mul
    (integrableOn_Ioi_cpow_of_lt (by simp; linarith : (-s-1).re < -1) zero_lt_one).aestronglyMeasurable

include count hc in
theorem tt_zeta_bound (s : ℂ) (hs : 1-δ/2 < s.re) :
    ∀ᵐ x ∂volume.restrict (Set.Ioi (1:ℝ)), ‖ttZetaIntegrand F κ s x‖ ≤ C * x^(-1-δ/2) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 1 < x := hx
  have hx0 := zero_lt_one.trans hx'
  rw [ttZetaIntegrand,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  refine le_trans (mul_le_mul_of_nonneg_right (count x hx'.le) (by positivity)) ?_
  rw [mul_assoc,← Real.rpow_add hx0]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx'.le (by simp; linarith)) hc

include count hd hc in
theorem tt_zeta_error_continuous : ContinuousAt (ttZetaError F κ) 1 := by
  have he : ∀ᶠ s : ℂ in 𝓝 1, 1-δ/2 < s.re ∧ 0 < s.re :=
    (Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (by simp; linarith : 1-δ/2 < (1:ℂ).re))).and
    (Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (by simp : 0 < (1:ℂ).re)))
  refine continuousAt_of_dominated (F:=ttZetaIntegrand F κ)
    (μ:=volume.restrict (Set.Ioi 1)) (he.mono fun s hs => tt_zeta_meas F κ s hs.2)
    (he.mono fun s hs => tt_zeta_bound hc count s hs.1)
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -1-δ/2 < -1) zero_lt_one).const_mul C) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 := zero_lt_one.trans (show 1 < x from hx)
  exact continuousAt_const.mul ((continuousAt_id.neg.sub continuousAt_const).const_cpow
    (.inl (Complex.ofReal_ne_zero.mpr hx0.ne')))

theorem tt_zeta_zero (F : Type) [Field F] [NumberField F] (κ : ℝ) : ttZetaRegular F κ 0 = κ := by
  simp [ttZetaRegular]

include count hd hc in
theorem tt_zeta_deriv :
    HasDerivAt (ttZetaRegular F κ) ((κ:ℂ) + ttZetaError F κ 1) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hu : ContinuousAt (fun t : ℂ => (κ:ℂ) + (1+t) * ttZetaError F κ (1+t)) 0 := by
    have hh : ContinuousAt (ttZetaError F κ) (1+0) := by
      rw [add_zero]
      exact tt_zeta_error_continuous hd hc count
    have ha : ContinuousAt (fun t : ℂ => 1+t) 0 := by fun_prop
    exact continuousAt_const.add (ha.mul (hh.comp ha))
  have he := hu.continuousWithinAt (s:={0}ᶜ)
  unfold ContinuousWithinAt at he
  simp only [add_zero,one_mul] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  rw [tt_zeta_zero,zero_add,smul_eq_mul,ttZetaRegular]
  field_simp
  ring

include count hd hc in
theorem tt_zeta_regular [IsTotallyReal F] (z : ℂ) (hz : 0 < z.re) :
    ttZetaRegular F κ z = z * ttDeletedZeta (F:=F) ∅ (1+z) := by
  let s := 1+z
  have hs : 1 < s.re := by simp [s,hz]
  have hi : IntegrableOn (ttZetaIntegrand F κ s) (Set.Ioi (1:ℝ)) :=
    Integrable.mono' ((integrableOn_Ioi_rpow_of_lt
      (by linarith : -1-δ/2 < -1) zero_lt_one).const_mul C)
      (tt_zeta_meas F κ s (by linarith)) (tt_zeta_bound hc count s (by linarith))
  have hs' : (-s).re < -1 := by simpa using hs
  have he : (∫ x in Set.Ioi (1:ℝ), (ttIdealCount F x:ℂ) * (x:ℂ)^(-s-1)) =
      ttZetaError F κ s + (κ:ℂ) * (∫ x in Set.Ioi (1:ℝ), (x:ℂ)^(-s)) := by
    rw [ttZetaError,← integral_const_mul,← integral_add hi
      ((integrableOn_Ioi_cpow_of_lt hs' zero_lt_one).const_mul (κ:ℂ))]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans (show 1 < x from hx)).ne'
    rw [ttZetaIntegrand,Complex.cpow_sub _ _ hx0,Complex.cpow_one]
    push_cast
    field_simp
    ring
  have hn : z ≠ 0 := by intro e; simp [e] at hz
  rw [(tt_ideal_euler (F:=F) s hs).unique (tt_ideal_dirichlet (F:=F) s hs),he,
    integral_Ioi_cpow_of_lt hs' zero_lt_one,Complex.ofReal_one,Complex.one_cpow,
    show -s+1 = -z by unfold s; ring,ttZetaRegular]
  unfold s
  field_simp
  ring_nf; simp

include count hd hc in
theorem tt_zeta_ray [IsTotallyReal F] :
    ∀ᶠ x : ℝ in 𝓝[>] 0, ttZetaRegular F κ x = x * ttDeletedZeta (F:=F) ∅ (1+x) := by
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact tt_zeta_regular hd hc count x hx


include count hd hc in
theorem tt_zeta_finite_part [IsTotallyReal F] :
    Tendsto (fun x : ℝ => ttDeletedZeta (F:=F) ∅ (1+x) - (κ:ℂ)/x) (𝓝[>] 0)
      (𝓝 ((κ:ℂ) + ttZetaError F κ 1)) := by
  have he := hasDerivAt_iff_tendsto_slope_zero.mp (tt_zeta_deriv hd hc count)
  have hx : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Complex.ofReal_ne_zero.mpr (show 0 < x from hx).ne'
  refine (he.comp hx).congr' ?_
  filter_upwards [tt_zeta_ray hd hc count,self_mem_nhdsWithin] with x h hx
  have hn := Complex.ofReal_ne_zero.mpr (show 0 < x from hx).ne'
  simp only [Function.comp_apply,zero_add,h,tt_zeta_zero,smul_eq_mul]
  field_simp
  exact mul_comm _ _

include count hd hc in
theorem tt_zeta_residue [IsTotallyReal F] :
    Tendsto (fun x : ℝ => (x:ℂ) * ttDeletedZeta (F:=F) ∅ (1+x)) (𝓝[>] 0) (𝓝 (κ:ℂ)) := by
  have hx : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  have he := (tt_zeta_deriv hd hc count).continuousAt.tendsto.comp hx
  rw [tt_zeta_zero] at he
  exact he.congr' (tt_zeta_ray hd hc count)

end QuadraticTwists.Hilbert.Hecke
