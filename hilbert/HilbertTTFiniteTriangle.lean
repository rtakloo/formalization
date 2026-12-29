import HilbertLineIntegral
import HilbertTTFiniteMellin
import HilbertRestrictedTest
import HilbertAdeleCompact

/-! §26, v1 lines 5866–5872 and 5889–5908. The finite triangular
functions and the restricted products of their local positive-phase
Fourier transforms. The flags are Weyl then lower. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Filter Topology
open scoped Classical ENNReal
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel mixedUnitCountable
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "Q" => HeightOneSpectrum (𝓞 F)
local notation "Af" => FiniteAdeleRing (𝓞 F) F
local notation "I" => Ideal (𝓞 F)
local notation "dF" => localExponent (differentIdeal ℤ (𝓞 F))

def ttFiniteTensor (g : ∀ w : P, fieldAt w → ℂ) (x : Af) :=
  ∏ᶠ w, g w (x w.maximalIdeal)

theorem tt_finite_tensor_regular (g : ∀ w : P, fieldAt w → ℂ)
    (T : Finset P) (hout : ∀ w ∉ T, g w = (w.maximalIdeal.adicCompletionIntegers F : Set (fieldAt w)).indicator (fun _ => 1))
    (hc : ∀ w, Continuous (g w)) (hk : ∀ w, HasCompactSupport (g w)) :
    Continuous (ttFiniteTensor g) ∧ HasCompactSupport (ttFiniteTensor g) := by
  let e : P ≃ Q := FinitePlace.equivHeightOneSpectrum
  let S := T.map e.toEmbedding
  let A := fun v : Q => (v.adicCompletionIntegers F : Set (v.adicCompletion F))
  let R := fun v : Q => v.adicCompletion F → ℂ
  let f := Equiv.piCongrLeft R e g
  have he (w : P) : f (e w) = g w := Equiv.piCongrLeft_apply_apply R e g w
  have ho (v : Q) : IsOpen (A v) := by
    unfold A
    rw [integral_ball]
    exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  have ha (v : Q) : IsCompact (A v) := by
    unfold A
    rw [integral_ball]
    exact isCompact_closedBall _ _
  have hs : ∀ v ∉ S, f v = (A v).indicator (fun _ => 1) := by
    intro v hv
    obtain ⟨w,rfl⟩ := e.surjective v
    rw [he]
    exact hout w (fun h => hv (mem_map.mpr ⟨w,h,rfl⟩))
  have hf : ttFiniteTensor g = fun x : Af => ∏ᶠ v : Q, f v (x v) := by
    funext x
    rw [← finprod_comp_equiv e]
    apply finprod_congr
    intro w
    rw [he]
    rfl
  rw [hf]
  constructor
  · apply restricted_continuous ho ha hs
    intro v _
    obtain ⟨w,rfl⟩ := e.surjective v
    rw [he]
    exact hc w
  apply restricted_support ha hs
  intro v _
  obtain ⟨w,rfl⟩ := e.surjective v
  rw [he]
  exact hk w

variable (E : Finset (FinitePlace F))
  (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure]
  (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
  (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)

def ttTriangleAt (a : I) (i j : Bool) (w : P) : fieldAt w → ℂ :=
  if hw : w ∈ E then ttSingularAverage w (ν w) (originalAt w (L w hw)) j i
  else fun z => ∫ y, ttTriangularAt w j i (localExponent a w) z y ∂(ν w).map Units.val

include mass in
theorem tt_triangle_good (a : I) (i j : Bool) (w : P) (hw : w ∉ E) (z : fieldAt w) :
    ttTriangleAt E L ν a i j w z =
    ∑ n ∈ range (localExponent a w + 1),
      (Metric.closedBall (0:fieldAt w) ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^n)).indicator
        (fun _ => (shellWeight w (localExponent a w):ℂ)) z := by
  have hm : ((ν w).map Units.val) (unitShell w) = 1 := by
    rw [Measure.map_apply (mixed_unit_embedding (fieldAt w)).measurable
      (show MeasurableSet (unitShell w) from
        (isClosed_eq continuous_norm continuous_const).measurableSet)]
    exact mass w
  have inv := mixed_field_dilation ν w
  rw [ttTriangleAt,dif_neg hw,(tt_triangular_average w _ inv hm j i _ z).2]
  exact (tt_upper_average w _ inv hm _ z).2

include mass in
theorem tt_triangle_regular (a : I) (i j : Bool) (w : P) :
    IsLocallyConstant (ttTriangleAt E L ν a i j w) ∧
      HasCompactSupport (ttTriangleAt E L ν a i j w) := by
  by_cases hw : w ∈ E
  · rw [ttTriangleAt,dif_pos hw]
    let M := L w hw
    have hl : IsLocallyConstant (originalAt w M) :=
      M.B.smooth.1.comp_continuous (IsHomeomorph.homeomorph M.H.e M.homeo).continuous
    exact (tt_singular_average w (ν w) _ hl (original_regular w M).2 j i).2
  let q := (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
  let r := localExponent a w
  let B := fun n : ℕ => Metric.closedBall (0:fieldAt w) (q^n)
  have hq : 1 < q := by unfold q; exact_mod_cast RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hp := zero_lt_one.trans hq
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have he : ∀ᶠ y in 𝓝 x, ∀ n ∈ range (r+1), y ∈ B n ↔ x ∈ B n := by
      refine (eventually_all_finset _).mpr fun n _ => ?_
      by_cases hx : x ∈ B n
      · have ho : IsOpen (B n) := IsUltrametricDist.isOpen_closedBall _ (pow_pos hp n).ne'
        filter_upwards [ho.mem_nhds hx] with y hy using iff_of_true hy hx
      have hc : IsClosed (B n) := Metric.isClosed_closedBall
      filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy using iff_of_false hy hx
    filter_upwards [he] with y hy
    rw [tt_triangle_good E L ν mass a i j w hw,tt_triangle_good E L ν mass a i j w hw]
    refine sum_congr rfl fun n hn => ?_
    have he' := hy n hn
    unfold B q at he'
    simp only [Set.indicator,he']
  apply (isCompact_closedBall (0:fieldAt w) (q^r)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  refine Classical.byContradiction fun hn => ?_
  apply hx
  rw [tt_triangle_good E L ν mass a i j w hw]
  refine sum_eq_zero fun n h => Set.indicator_of_not_mem (fun he => hn ?_) _
  exact Metric.closedBall_subset_closedBall (pow_le_pow_right₀ hq.le
    (show n ≤ r from Nat.le_of_lt_succ (mem_range.mp h))) he

omit [∀ w, (ν w).IsHaarMeasure] in
include cover in
theorem tt_triangle_transform (a : I) (i j : Bool) (w : P) (x : fieldAt w) :
    ttBadFourier w (ttTriangleAt E L ν a i j w) x = ttFiniteIntegrand E L ν a i j (-1) w x := by
  simp only [ttFiniteIntegrand,add_neg_cancel,Complex.cpow_zero,mul_one,ttTriangleAt]
  by_cases hw : w ∈ E
  · rw [dif_pos hw,dif_pos hw]
  rw [dif_neg hw,dif_neg hw,ttBadFourier,differentScale,mixed_different_support E cover w hw]
  simp only [pow_zero,Real.sqrt_one,inv_one,ENNReal.ofReal_one,one_smul]
  apply integral_congr_ae
  filter_upwards with z
  rw [mul_comm z x,mul_comm]

include mass in
theorem tt_triangle_dual_regular (a : I) (i j : Bool) (w : P) :
    Continuous (ttBadFourier w (ttTriangleAt E L ν a i j w)) ∧
      HasCompactSupport (ttBadFourier w (ttTriangleAt E L ν a i j w)) := by
  obtain ⟨hl,hc⟩ := tt_triangle_regular E L ν mass a i j w
  obtain ⟨ht,_,R,_,hr⟩ := tt_bad_fourier_data w _ hl hc
  refine ⟨ht,?_⟩
  apply (isCompact_closedBall (0:fieldAt w)
    ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^R)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hx (hr x h)


include mass cover in
theorem tt_triangle_omitted (a : I) (i j : Bool) (w : P) (hw : w ∉ E)
    (hz : localExponent a w = 0) :
    let b := (w.maximalIdeal.adicCompletionIntegers F : Set (fieldAt w)).indicator (fun _ => (1:ℂ))
    ttTriangleAt E L ν a i j w = b ∧ ttBadFourier w (ttTriangleAt E L ν a i j w) = b := by
  intro b
  have h := mixed_trace_exact w
  rw [mixed_different_support E cover w hw] at h
  have hm : ((ν w).map Units.val) (unitShell w) = 1 := by
    rw [Measure.map_apply (mixed_unit_embedding (fieldAt w)).measurable
      (show MeasurableSet (unitShell w) from
        (isClosed_eq continuous_norm continuous_const).measurableSet)]
    exact mass w
  have inv := mixed_field_dilation ν w
  constructor
  · funext x
    rw [tt_triangle_good E L ν mass a i j w hw x,hz]
    simp [b,integral_ball,shellWeight]
  funext x
  rw [tt_triangle_transform E L ν cover a i j w x,ttFiniteIntegrand,dif_neg hw,
    add_neg_cancel,Complex.cpow_zero,mul_one]
  simp_rw [fun z => (tt_triangular_average w _ inv hm j i (localExponent a w) z).2]
  change ttUpperFourier w _ (mixedTraceChar w) _ x = _
  rw [tt_upper_fourier w _ inv hm h (conductor_character w h).1,hz]
  simp [b,integral_ball,shellWeight,Set.indicator,Metric.mem_closedBall]

include mass in
theorem tt_triangle_zero (a : I) (i : Bool) :
    ttFiniteTensor (ttTriangleAt E L ν a i true) 0 =
      ttFiniteTensor (ttTriangleAt E L ν a i false) 0 := by
  apply finprod_congr
  intro w
  change ttTriangleAt E L ν a i true w 0 = ttTriangleAt E L ν a i false w 0
  by_cases hw : w ∈ E
  · simp only [ttTriangleAt,dif_pos hw,tt_singular_zero]
  rw [tt_triangle_good E L ν mass a i true w hw,tt_triangle_good E L ν mass a i false w hw]

include mass cover in
theorem tt_triangle_tensor {a : I} (ha : a ≠ 0) (i j : Bool) :
    let g := ttTriangleAt E L ν a i j
    let k := fun w => ttBadFourier w (g w)
    Continuous (ttFiniteTensor g) ∧ HasCompactSupport (ttFiniteTensor g) ∧
    Continuous (ttFiniteTensor k) ∧ HasCompactSupport (ttFiniteTensor k) := by
  intro g k
  obtain ⟨U,hU,_⟩ := ideal_places ha
  have he (w : P) (hw : w ∉ E ∪ U) := tt_triangle_omitted E L ν mass cover a i j w
    (fun h => hw (mem_union.mpr (Or.inl h))) (hU w (fun h => hw (mem_union.mpr (Or.inr h))))
  have hg := tt_triangle_regular E L ν mass a i j
  have hk := tt_triangle_dual_regular E L ν mass a i j
  exact (tt_finite_tensor_regular g (E ∪ U) (fun w hw => (he w hw).1)
    (fun w => (hg w).1.continuous) (fun w => (hg w).2)).imp_right fun h =>
      ⟨h,tt_finite_tensor_regular k (E ∪ U) (fun w hw => (he w hw).2)
        (fun w => (hk w).1) (fun w => (hk w).2)⟩

section
variable [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)] [BorelSpace (FiniteAdeleRing (𝓞 F) F)]

theorem tt_finite_tensor_integral (μ : Measure Af) [μ.IsAddHaarMeasure] (T : Finset P)
    (g : ∀ w : P, fieldAt w → ℂ)
    (hout : ∀ w ∉ T, g w =
      (w.maximalIdeal.adicCompletionIntegers F : Set (fieldAt w)).indicator (fun _ => 1))
    (hc : ∀ w, Continuous (g w)) :
    (∫ z, ttFiniteTensor g z ∂μ) = ((μ (integralAdeles F)).toReal:ℂ) *
      ∏ w ∈ T, ∫ x, g w x ∂localHaar w.maximalIdeal := by
  let U : AddSubgroup Af := {
    carrier := {x | ∀ v : Q, FinitePlace.mk v ∉ T → x v ∈ v.adicCompletionIntegers F}
    zero_mem' := fun _ _ => zero_mem _
    add_mem' := fun hx hy v h => add_mem (hx v h) (hy v h)
    neg_mem' := fun hx v h => neg_mem (hx v h) }
  have ho : IsOpen (U : Set Af) := by
    apply RestrictedProduct.isOpen_forall_imp_mem (p := fun v : Q => FinitePlace.mk v ∉ T)
    intro v
    exact Valued.valuationSubring_isOpen _
  let p : Af →+ (∀ w : T, fieldAt w.val) := {
    toFun := fun z w => z w.val.maximalIdeal
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  have hp : Measurable p := by
    apply Continuous.measurable
    exact continuous_pi fun w => (continuous_apply w.val.maximalIdeal).comp
      RestrictedProduct.continuous_coe
  have hl (y : ∀ w : T, fieldAt w.val) : ∃ x ∈ U, p x = y := by
    obtain ⟨x,hx,he⟩ := finite_lift T y
    exact ⟨x,hx,funext he⟩
  let W := Set.univ.pi fun w : T => (w.val.maximalIdeal.adicCompletionIntegers F : Set (fieldAt w.val))
  have hw : IsOpen W := by
    apply isOpen_set_pi Set.finite_univ
    intro w _
    rw [integral_ball]
    exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  have he : p ⁻¹' W ∩ (U : Set Af) = integralAdeles F := by
    ext z
    constructor
    · rintro ⟨hf,ha⟩ v
      by_cases h : FinitePlace.mk v ∈ T
      · have hh := hf ⟨_,h⟩ (Set.mem_univ _)
        exact Eq.mp (congrArg (fun u : Q => z u ∈ u.adicCompletionIntegers F)
          (FinitePlace.maximalIdeal_mk v)) hh
      exact ha v h
    exact fun ha => ⟨fun w _ => ha w.val.maximalIdeal,fun v _ => ha v⟩
  let m := Measure.pi (fun w : T => localHaar w.val.maximalIdeal)
  let c := μ (integralAdeles F)
  have h0 : c ≠ 0 := ((integral_open F).measure_pos μ
    ⟨0,fun _ => zero_mem _⟩).ne'
  have h1 : c ≠ ∞ := (integral_compact F).measure_lt_top.ne
  letI : m.IsAddLeftInvariant := Measure.pi.isAddLeftInvariant _
  letI : SigmaFinite (c • m) := by
    rw [← ENNReal.coe_toNNReal h1]
    change SigmaFinite (c.toNNReal • m)
    unfold m
    infer_instance
  letI : MeasurableAdd Af := by
    constructor
    · intro x; exact (continuous_const.add continuous_id).measurable
    · intro x; exact (continuous_id.add continuous_const).measurable
  have hmass : (c • m) W = c := by
    rw [Measure.smul_apply,smul_eq_mul]
    simp [m,W,Measure.pi_pi,unit_mass]
  have hproj := haar_projection μ (c • m) U p hp hl W hw
    ⟨0,fun _ _ => zero_mem _⟩ (hmass.trans_ne h0) (hmass.trans_ne h1) (by rw [he,hmass])
  let f := fun y : ∀ w : T, fieldAt w.val => ∏ w : T, g w.val (y w)
  have hf : Measurable f := Finset.measurable_prod _ fun w _ =>
    (hc w.val).measurable.comp (measurable_pi_apply w)
  have hfun : ttFiniteTensor g = (U : Set Af).indicator (fun z => f (p z)) := by
    funext z
    have hZ : {w : P | z w.maximalIdeal ∉ w.maximalIdeal.adicCompletionIntegers F}.Finite := by
      have h : {v : Q | z v ∉ v.adicCompletionIntegers F}.Finite := z.2
      exact h.preimage (FinitePlace.equivHeightOneSpectrum (K:=F)).injective.injOn
    have hs : Function.mulSupport (fun w => g w (z w.maximalIdeal)) ⊆
        (↑T : Set P) ∪ {w : P | z w.maximalIdeal ∉ w.maximalIdeal.adicCompletionIntegers F} := by
      intro w h
      refine Classical.byContradiction fun hn => ?_
      apply h
      dsimp only
      rw [hout w (fun e => hn (Or.inl e)),Set.indicator_of_mem
        (show z w.maximalIdeal ∈ w.maximalIdeal.adicCompletionIntegers F from
          Classical.byContradiction fun e => hn (Or.inr e))]
    unfold ttFiniteTensor
    by_cases hz : z ∈ U
    · rw [Set.indicator_of_mem hz]
      change _ = ∏ w : T, g w.val (z w.val.maximalIdeal)
      rw [prod_coe_sort T (fun w => g w (z w.maximalIdeal))]
      apply finprod_eq_prod_of_mulSupport_subset
      intro w h
      refine Classical.byContradiction fun hn => ?_
      exact ((hs h).resolve_left hn) (hz w.maximalIdeal (by simpa using hn))
    rw [Set.indicator_of_not_mem hz]
    change ¬∀ v : Q, FinitePlace.mk v ∉ T → z v ∈ v.adicCompletionIntegers F at hz
    push_neg at hz
    obtain ⟨v,hv,hn⟩ := hz
    refine finprod_eq_zero _ (FinitePlace.mk v) ?_ ((T.finite_toSet.union hZ).subset hs)
    rw [hout _ hv,Set.indicator_of_not_mem]
    exact Eq.mp (congrArg (fun u : Q => z u ∉ u.adicCompletionIntegers F)
      (FinitePlace.maximalIdeal_mk v).symm) hn
  rw [hfun,integral_indicator ho.measurableSet,
    ← integral_map hp.aemeasurable hf.aestronglyMeasurable,hproj.map_eq,
    integral_smul_measure,Complex.real_smul]
  letI : ∀ w : T, MeasureSpace (fieldAt w.val) :=
    fun w => ⟨localHaar w.val.maximalIdeal⟩
  letI : ∀ w : T, SigmaFinite (volume : Measure (fieldAt w.val)) :=
    fun w => inferInstanceAs (SigmaFinite (localHaar w.val.maximalIdeal))
  have hprod := integral_fintype_prod_eq_prod T (E:=fun w : T => fieldAt w.val) (fun w => g w.val)
  rw [← prod_coe_sort T (fun w : P => ∫ x, g w x ∂localHaar w.maximalIdeal)]
  exact congrArg (fun b : ℂ => (c.toReal:ℂ) * b) hprod

end

theorem tt_finite_numerator (x : Af) :
    {w : P | x w.maximalIdeal ∉ w.maximalIdeal.adicCompletionIntegers F}.Finite := by
  have h : {v : Q | x v ∉ v.adicCompletionIntegers F}.Finite := x.2
  exact h.preimage (FinitePlace.equivHeightOneSpectrum (K:=F)).injective.injOn

theorem tt_finite_phase_support (x : Af) :
    (Function.mulSupport (fun w : P => mixedTraceChar w (x w.maximalIdeal))).Finite := by
  apply (tt_finite_numerator x).subset
  intro w hw h
  exact hw (mixed_trace_char_one w _ ((completion_le _ _).mpr h))

theorem tt_finite_phase_continuous :
    IsLocallyConstant (ttFiniteTensor (F:=F) mixedTraceChar) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hu : (fun y : Af => y-x) ⁻¹' integralAdeles F ∈ 𝓝 x :=
    ((integral_open F).preimage (continuous_id.sub continuous_const)).mem_nhds
      (by simp only [Set.mem_preimage,id_eq,sub_self]; exact fun _ => zero_mem _)
  filter_upwards [hu] with y hy
  apply finprod_congr
  intro w
  have he := mixed_trace_char_one w ((y-x) w.maximalIdeal) ((completion_le _ _).mpr (hy w.maximalIdeal))
  have ha := (mixed_trace_exact w).add ((y-x) w.maximalIdeal) (x w.maximalIdeal)
  rw [he,one_mul] at ha
  change mixedTraceChar w (y w.maximalIdeal - x w.maximalIdeal + x w.maximalIdeal) = _ at ha
  simpa only [sub_add_cancel] using ha
variable [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)] [BorelSpace (FiniteAdeleRing (𝓞 F) F)]

/- The finite additive measure is calibrated by one compact open box.
All local constants from the different are included exactly once. -/
include mass cover in
theorem tt_triangle_fourier (μ : Measure Af) [μ.IsAddHaarMeasure]
    (hm : μ (integralAdeles F) = ∏ w ∈ E, differentScale dF w)
    {a : I} (ha : a ≠ 0) (i j : Bool) (x : Af) :
    (∫ z, ttFiniteTensor (ttTriangleAt E L ν a i j) z *
      ttFiniteTensor mixedTraceChar (z*x) ∂μ) =
      ttFiniteTensor (ttFiniteIntegrand E L ν a i j (-1)) x := by
  obtain ⟨S,hS,_⟩ := ideal_places ha
  let X := (tt_finite_numerator x).toFinset
  let T := E ∪ S ∪ X
  let g := ttTriangleAt E L ν a i j
  let b := fun w : P => ttBadFourier w (g w)
  let f := fun (w : P) (z : fieldAt w) => g w z * mixedTraceChar w (z*x w.maximalIdeal)
  have ht (w : P) (hw : w ∉ T) : w ∉ E ∧ w ∉ S ∧ x w.maximalIdeal ∈ w.maximalIdeal.adicCompletionIntegers F := by
    simpa only [T,X,mem_union,Set.Finite.mem_toFinset,Set.mem_setOf_eq,not_or,not_not,
      and_assoc] using hw
  have hg (w : P) (hw : w ∉ T) := tt_triangle_omitted E L ν mass cover a i j w
    (ht w hw).1 (hS w (ht w hw).2.1)
  have hout (w : P) (hw : w ∉ T) : f w =
      (w.maximalIdeal.adicCompletionIntegers F : Set (fieldAt w)).indicator (fun _ => 1) := by
    funext z
    unfold f g
    rw [(hg w hw).1]
    by_cases hz : z ∈ w.maximalIdeal.adicCompletionIntegers F
    · rw [mixed_trace_char_one w (z*x w.maximalIdeal) ((completion_le _ _).mpr (mul_mem hz (ht w hw).2.2)),mul_one]
    rw [Set.indicator_of_not_mem hz,zero_mul]
  have hc (w : P) : Continuous (f w) :=
    (tt_triangle_regular E L ν mass a i j w).1.continuous.mul
      ((conductor_character w (mixed_trace_exact w)).1.comp (continuous_id.mul continuous_const))
  have hfun : (fun z : Af => ttFiniteTensor (ttTriangleAt E L ν a i j) z *
      ttFiniteTensor mixedTraceChar (z*x)) = ttFiniteTensor f := by
    funext z
    have hs : (Function.mulSupport (fun w : P => g w (z w.maximalIdeal))).Finite := by
      apply (T.finite_toSet.union (tt_finite_numerator z)).subset
      intro w hw
      refine Classical.byContradiction fun hn => ?_
      apply hw
      dsimp only
      unfold g
      rw [(hg w (fun e => hn (Or.inl e))).1,Set.indicator_of_mem
        (show z w.maximalIdeal ∈ w.maximalIdeal.adicCompletionIntegers F from
          Classical.byContradiction fun e => hn (Or.inr e))]
    exact (finprod_mul_distrib hs (tt_finite_phase_support (z*x))).symm
  have hb : ttFiniteIntegrand E L ν a i j (-1) = b := by
    funext w y
    exact (tt_triangle_transform E L ν cover a i j w y).symm
  have he : (E : Finset P) ⊆ T := fun _ h => mem_union.mpr (Or.inl (mem_union.mpr (Or.inl h)))
  have hwt : (∏ w ∈ E, differentScale dF w) = ∏ w ∈ T, differentScale dF w := by
    apply prod_subset he
    intro w _ hw
    simp [differentScale,mixed_different_support E cover w hw]
  have hs : Function.mulSupport (fun w : P => b w (x w.maximalIdeal)) ⊆ ↑T := by
    intro w hw
    refine Classical.byContradiction fun hn => ?_
    apply hw
    dsimp only
    unfold b g
    rw [(hg w hn).2,Set.indicator_of_mem (ht w hn).2.2]
  rw [hfun,tt_finite_tensor_integral μ T f hout hc,hm,hwt,hb,ttFiniteTensor,
    finprod_eq_prod_of_mulSupport_subset _ hs,ENNReal.toReal_prod,Complex.ofReal_prod,
    ← prod_mul_distrib]
  refine prod_congr rfl fun w _ => ?_
  unfold b ttBadFourier
  rw [integral_smul_measure,Complex.real_smul]


include mass cover in
theorem tt_triangle_lc (μ : Measure Af) [μ.IsAddHaarMeasure]
    (hm : μ (integralAdeles F) = ∏ w ∈ E, differentScale dF w)
    {a : I} (ha : a ≠ 0) (i j : Bool) :
    let f := ttFiniteTensor (ttTriangleAt E L ν a i j)
    let k := ttFiniteTensor (ttFiniteIntegrand E L ν a i j (-1))
    IsLocallyConstant f ∧ HasCompactSupport f ∧ IsLocallyConstant k ∧ HasCompactSupport k := by
  intro f k
  obtain ⟨_,hf,_,hk⟩ := tt_triangle_tensor E L ν mass cover ha i j
  have he : ttFiniteIntegrand E L ν a i j (-1) =
      fun w => ttBadFourier w (ttTriangleAt E L ν a i j w) := by
    funext w y
    exact (tt_triangle_transform E L ν cover a i j w y).symm
  refine ⟨?_,hf,?_,by unfold k; rw [he]; exact hk⟩
  · obtain ⟨S,hS,_⟩ := ideal_places ha
    let T := E ∪ S
    let g := ttTriangleAt E L ν a i j
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hu : (fun y : Af => y-x) ⁻¹' integralAdeles F ∈ 𝓝 x :=
      ((integral_open F).preimage (continuous_id.sub continuous_const)).mem_nhds
        (by simp only [Set.mem_preimage,id_eq,sub_self]; exact fun _ => zero_mem _)
    have hv : ∀ᶠ y in 𝓝 x, ∀ w ∈ T, g w (y w.maximalIdeal) = g w (x w.maximalIdeal) := by
      refine (eventually_all_finset _).mpr fun w _ => ?_
      have hp : Continuous (fun z : Af => z w.maximalIdeal) :=
        (continuous_apply w.maximalIdeal).comp RestrictedProduct.continuous_coe
      exact (IsLocallyConstant.iff_eventually_eq _).mp
        ((tt_triangle_regular E L ν mass a i j w).1.comp_continuous hp) x
    filter_upwards [hu,hv] with y hy hv'
    apply finprod_congr
    intro w
    by_cases hw : w ∈ T
    · exact hv' w hw
    have hout := (tt_triangle_omitted E L ν mass cover a i j w
      (fun h => hw (mem_union.mpr (Or.inl h))) (hS w (fun h => hw (mem_union.mpr (Or.inr h))))).1
    have heq : y w.maximalIdeal ∈ w.maximalIdeal.adicCompletionIntegers F ↔
        x w.maximalIdeal ∈ w.maximalIdeal.adicCompletionIntegers F := by
      have hh : y w.maximalIdeal - x w.maximalIdeal ∈ w.maximalIdeal.adicCompletionIntegers F :=
        hy w.maximalIdeal
      exact ⟨fun h => by simpa using sub_mem h hh,fun h => by simpa using add_mem hh h⟩
    rw [hout]
    simp only [Set.indicator,SetLike.mem_coe,heq]
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  let p := fun z : Af × Af => ttFiniteTensor mixedTraceChar (z.2*z.1)
  have hp : IsLocallyConstant p := tt_finite_phase_continuous.comp_continuous
    (continuous_snd.mul continuous_fst)
  let A := {z : Af × Af | p z = p (x,z.2)}
  have ho : IsOpen A := by
    have h := hp.comp_continuous (show Continuous (fun z : Af × Af => (x,z.2)) from
      continuous_const.prodMk continuous_snd)
    simpa only [A,Pi.sub_apply,Function.comp_apply,sub_eq_zero] using (hp.sub h).isOpen_fiber 0
  have hs : ({x}:Set Af) ×ˢ tsupport f ⊆ A := by
    rintro ⟨y,z⟩ ⟨hy,_⟩
    change y = x at hy
    subst y
    exact rfl
  obtain ⟨U,V,hu,_,hx,hv,hA⟩ := generalized_tube_lemma isCompact_singleton hf.isCompact ho hs
  filter_upwards [hu.mem_nhds (Set.singleton_subset_iff.mp hx)] with y hy
  unfold k
  rw [← tt_triangle_fourier E L ν mass cover μ hm ha i j,
    ← tt_triangle_fourier E L ν mass cover μ hm ha i j]
  apply integral_congr_ae
  filter_upwards with z
  change f z * p (y,z) = f z * p (x,z)
  by_cases h : f z = 0
  · simp [h]
  exact congrArg (f z * ·) (hA (a:=(y,z)) ⟨hy,hv (subset_tsupport f h)⟩)

end QuadraticTwists.Hilbert.Hecke
