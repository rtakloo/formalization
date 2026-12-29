import HilbertTTRealDiagonal
import HilbertMixedRealFourier
import HilbertTTRadialLift
import HilbertRealFourierOne

/-!
# §26, TeX lines 5919–5946. The Fourier pair in the radial Poisson step

The positive phase is that of lines 5405–5408, 5878–5891 and (HT).
We extend the inversion argument of WW-F255 to every real frequency,
including zero and the reflected lower triangle. The finite transform
uses the specified finite additive measure. The constants from the
real profiles in (HT) are moved into its scalar coefficient.
-/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset
open scoped Classical FourierTransform RealInnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

def ttRadialGamma (h : ℕ) := freq^h / ((h-1).factorial : ℂ)

theorem tt_radial_axis_laplace (h : ℕ) (hh : 2 ≤ h) (x : ℝ) :
    wtFourierInput (h-1) 1 x = ttRadialGamma h * ttRadialAxis true h x := by
  unfold wtFourierInput ttRadialGamma ttRadialAxis
  rw [show h-1+1=h by omega]
  by_cases hx : 0 < x
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx),if_pos rfl,if_pos hx]
    simp [wtLaplace,freq,Complex.ofReal_exp]
  rw [Set.indicator_of_not_mem (show x ∉ Set.Ioi 0 from hx),if_pos rfl,if_neg hx,mul_zero]

theorem tt_radial_axis_continuous (h : ℕ) (hh : 2 ≤ h) (dual : Bool) :
    Continuous (ttRadialAxis dual h) := by
  cases dual
  · unfold ttRadialAxis
    simp only [Bool.false_eq_true,if_false]
    refine Continuous.inv₀ (by fun_prop) fun x => pow_ne_zero _ ?_
    intro he
    have := congrArg Complex.re he
    simp at this
  · have he : ttRadialAxis true h =
        fun y : ℝ => (↑((max y 0)^(h-1) * Real.exp (-(2*Real.pi)*y)) : ℂ) := by
      funext y
      rcases lt_or_ge 0 y with hy|hy
      · simp [ttRadialAxis,hy,max_eq_left hy.le]
      simp [ttRadialAxis,not_lt.mpr hy,max_eq_right hy,zero_pow (show h-1 ≠ 0 by omega)]
    rw [he]; fun_prop

theorem tt_radial_axis_direct (h : ℕ) (hh : 2 ≤ h) (x : ℝ) :
    𝓕 (wtFourierInput (h-1) 1) x = ttRadialAxis false h x := by
  rw [wt_transform (h-1) (by simp : 0 < (1:ℂ).re),show h-1+1=h by omega]
  simp [ttRadialAxis,mul_comm]

theorem tt_radial_axis_inverse (h : ℕ) (hh : 2 ≤ h) (t : ℝ) :
    (∫ x : ℝ, charOne (x*t) * ttRadialAxis false h x) =
      ttRadialGamma h * ttRadialAxis true h t := by
  have hi : Integrable (wtFourierInput (h-1) 1) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      ((wt_laplace_int _ (wt_rate_pos (by simp : 0 < (1:ℂ).re))).const_mul _)
  have hc : Continuous (wtFourierInput (h-1) 1) := by
    rw [show wtFourierInput (h-1) 1 = _ from funext (tt_radial_axis_laplace h hh)]
    exact continuous_const.mul (tt_radial_axis_continuous h hh true)
  have hi' := hi.fourier_inversion (wt_transform_int (h-1) (by omega) (by simp))
    (hc.continuousAt (x:=t))
  rw [Real.fourierIntegralInv_eq',tt_radial_axis_laplace h hh] at hi'
  refine Eq.trans ?_ hi'
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp [tt_radial_axis_direct h hh,charOne,freq,smul_eq_mul,real_inner_comm,mul_comm])

theorem tt_radial_axis_signed (h : ℕ) (hh : 2 ≤ h) (ε : ℝ) (he : |ε| = 1) (t : ℝ) :
    Integrable (fun x : ℝ => charOne (x*t) * ttRadialAxis false h (ε*x)) ∧
    (∫ x : ℝ, charOne (x*t) * ttRadialAxis false h (ε*x)) =
      ttRadialGamma h * ttRadialAxis true h (ε*t) := by
  constructor
  · have hi : Integrable (ttRadialAxis false h) := by
      rw [← funext (tt_radial_axis_direct h hh)]
      exact wt_transform_int (h-1) (by omega) (by simp)
    have he' : ε ≠ 0 := by intro h0; simp [h0] at he
    have hm := (integrable_comp_mul_left_iff _ he').mpr hi
    refine hm.norm.mono' ((Continuous.mul (by unfold charOne; fun_prop)
      ((tt_radial_axis_continuous h hh false).comp (continuous_const.mul continuous_id))).aestronglyMeasurable) ?_
    filter_upwards with x
    simp [norm_mul,char_norm]
  rw [← tt_radial_axis_inverse h hh]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with rfl|rfl
  · simp
  rw [← integral_neg_eq_self (fun x : ℝ => charOne (x * (-1*t)) * ttRadialAxis false h x)]
  simp

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "Af" => FiniteAdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F
attribute [local instance] adelicMeas adelicBorel
local instance ttAfMeas : MeasurableSpace Af := borel _
local instance ttAfBorel : BorelSpace Af := ⟨rfl⟩

def ttRadialChart (p : Af × (V → ℝ)) : A :=
  (fun j => (archCoord j).symm (p.2 j),p.1)

def ttRadialAdditive (ν : Measure Af) : Measure A :=
  (ν.prod volume).map ttRadialChart

def ttRadialPhase (ψ : Af → ℂ) (x : A) :=
  ψ x.2 * ∏ j, charOne (realAxisCoord j x)

def ttRadialDual (ν : Measure Af) (ψ f : Af → ℂ) (h : V → ℕ) (y : Af) :=
  (∫ x, ψ (x*y) * f x ∂ν) * ∏ j, ttRadialGamma (h j)

theorem tt_radial_chart_measurable : Measurable (ttRadialChart (F:=F)) := by
  have hc : Continuous (ttRadialChart (F:=F)) := by
    refine Continuous.prodMk (continuous_pi fun j => ?_) continuous_fst
    exact (InfinitePlace.Completion.isometryEquivRealOfIsReal
      (IsTotallyReal.isReal j)).symm.continuous.comp ((continuous_apply j).comp continuous_snd)
  exact hc.measurable

theorem tt_radial_tensor {X W : Type} [MeasurableSpace X] [Fintype W]
    (ν : Measure X) [SigmaFinite ν] (P : X → ℂ) (Q : W → ℝ → ℂ)
    (hp : Integrable P ν) (hq : ∀ j, Integrable (Q j)) :
    let g := fun p : X × (W → ℝ) => P p.1 * ∏ j, Q j (p.2 j)
    Integrable g (ν.prod volume) ∧
    (∫ p, g p ∂ν.prod volume) = (∫ x, P x ∂ν) * ∏ j, ∫ x, Q j x := by
  refine ⟨hp.mul_prod (Integrable.fintype_prod hq),?_⟩
  rw [integral_prod_mul P (fun x : W → ℝ => ∏ j, Q j (x j)),
    integral_fintype_prod_eq_prod W (E:=fun _ => ℝ) Q]

theorem tt_radial_adelic_transform (ν : Measure Af) [SigmaFinite ν] [IsLocallyFiniteMeasure ν]
    (ψ f : Af → ℂ) (hψ : Continuous ψ) (hf : Continuous f) (hs : HasCompactSupport f)
    (h : V → ℕ) (hh : ∀ j, 2 ≤ h j) (ε : V → ℝ) (he : ∀ j, |ε j| = 1)
    (y : A) :
    let H := fun x => ttRadialPhase ψ (x*y) * ttRadialTest false h ε f x
    Integrable H (ttRadialAdditive ν) ∧
      (∫ x, H x ∂ttRadialAdditive ν) = ttRadialTest true h ε (ttRadialDual ν ψ f h) y := by
  intro H
  let P := fun x : Af => ψ (x*y.2) * f x
  let Q := fun (j : V) (x : ℝ) => charOne (x * realAxisCoord j y) * ttRadialAxis false (h j) (ε j*x)
  have hp : Integrable P ν :=
    ((hψ.comp (continuous_id.mul continuous_const)).mul hf).integrable_of_hasCompactSupport
      (hs.mul_left)
  have hq (j : V) : Integrable (Q j) := (tt_radial_axis_signed _ (hh j) _ (he j) _).1
  have hc (j : V) : Continuous (fun x : A => realAxisCoord j x) :=
    (continuous_apply j).comp upper_proj_continuous
  have hH : Continuous H := by
    refine Continuous.mul ((hψ.comp (continuous_snd.comp (continuous_id.mul continuous_const))).mul
      (continuous_finset_prod univ (fun j _ => ?_))) ((hf.comp continuous_snd).mul
      (continuous_finset_prod univ (fun j _ => ?_)))
    · exact (show Continuous charOne by unfold charOne; fun_prop).comp
        ((hc j).comp (continuous_id.mul continuous_const))
    · exact (tt_radial_axis_continuous _ (hh j) false).comp (continuous_const.mul (hc j))
  have heq : H ∘ ttRadialChart = fun p : Af × (V → ℝ) => P p.1 * ∏ j, Q j (p.2 j) := by
    funext p
    have hj (j : V) : realAxisCoord j (ttRadialChart p) = p.2 j :=
      (archCoord j).apply_symm_apply _
    simp only [Function.comp_apply,H,ttRadialTest,ttRadialPhase,map_mul,hj,Q,prod_mul_distrib]
    change (ψ (p.1*y.2) * _) * (f p.1 * _) = (ψ (p.1*y.2) * f p.1) * _
    rw [mul_mul_mul_comm]
  unfold ttRadialAdditive
  rw [integrable_map_measure hH.aestronglyMeasurable tt_radial_chart_measurable.aemeasurable,
    integral_map tt_radial_chart_measurable.aemeasurable hH.aestronglyMeasurable]
  have ht := tt_radial_tensor ν P Q hp hq
  change Integrable (H ∘ ttRadialChart) (ν.prod volume) ∧
    (∫ p, (H ∘ ttRadialChart) p ∂ν.prod volume) = _
  rw [heq]
  refine ⟨ht.1, ht.2.trans ?_⟩
  have hj (j : V) : (∫ x, Q j x) = ttRadialGamma (h j) *
      ttRadialAxis true (h j) (ε j * realAxisCoord j y) :=
    (tt_radial_axis_signed _ (hh j) _ (he j) _).2
  simp only [hj,prod_mul_distrib,ttRadialTest,ttRadialDual, P,mul_assoc]

/-- Identification of the lower test under inversion of y. -/
theorem tt_radial_lower_matrix (h : ℕ) (hh : 2 ≤ h) (z : ℝ) (y : ℝˣ) :
    realProjector (2*h-1) !![y.val,0;z*y.val,1] =
    realProjector (2*h-1) !![(y⁻¹).val,-z;0,1] := by
  have he : Even (2*h-1+1) := ⟨h,by omega⟩
  have hm : (!![y.val,0;z*y.val,1] : Matrix (Fin 2) (Fin 2) ℝ) =
      y.val • !![1,0;z,(y⁻¹).val] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_comm,y.ne_zero]
  rw [hm,real_scalar _ he _ y.ne_zero]
  simp [realProjector,Matrix.det_fin_two,add_comm]

theorem tt_radial_right_matrix (h : ℕ) (hh : 2 ≤ h) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    realProjector (2*h-1) (M * mixed 0) =
      Complex.I^(2*h) * realProjector (2*h-1) M := by
  have he : Even (2*h-1+1) := ⟨h,by omega⟩
  rw [← show Complex.I^(2*h-1+1) = Complex.I^(2*h) by rw [show 2*h-1+1=2*h by omega],
    ← mixed_real_sign _ he,← mixed_real_left _ he]
  unfold realProjector
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm M.det]
  simp only [Matrix.mul_apply,Fin.sum_univ_two,mixed]
  simp
  ring_nf

def ttRadialTriangle (lower right : Bool) (z : ℝ) (y : ℝˣ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let M := if lower then !![y.val,0;z*y.val,1] else !![y.val,z;0,1]
  if right then M * mixed 0 else M

def ttRadialFactor (h : ℕ) (right : Bool) : ℂ :=
  (if right then Complex.I^(2*h) else 1) * ttRealMass h

theorem tt_radial_matrix_average (ρ : Measure ℝˣ) [ρ.IsHaarMeasure]
    (hρ : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (h : ℕ) (hh : 2 ≤ h) (lower right : Bool) (z : ℝ) :
    let g := fun y => realProjector (2*h-1) (ttRadialTriangle lower right z y)
    Integrable g ρ ∧ (∫ y, g y ∂ρ) =
      ttRadialFactor h right * ttRadialAxis false h ((if lower then -1 else 1)*z) := by
  letI : BorelSpace ℝˣ := mixedUnitBorel
  letI : LocallyCompactSpace ℝˣ :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := ℝ)).locallyCompactSpace
  letI : SecondCountableTopology ℝˣ := Units.isEmbedding_val₀.secondCountableTopology
  let ξ : ℝ := (if lower then -1 else 1)*z
  let u := fun y : ℝˣ => realProjector (2*h-1) !![y.val,ξ;0,1]
  let c := if right then Complex.I^(2*h) else 1
  have hu : Integrable u ρ ∧ (∫ y, u y ∂ρ) = ttRealMass h * ttRadialAxis false h ξ := by
    simpa [u,ttRadialAxis,div_eq_mul_inv] using tt_real_upper ρ hρ hh ξ
  intro g
  have he : g = fun y => c * u (if lower then y⁻¹ else y) := by
    funext y
    cases right <;> cases lower <;>
      simp only [g,ttRadialTriangle,tt_radial_right_matrix h hh,tt_radial_lower_matrix h hh,ξ,c,u,
        Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul]
  rw [he,integral_const_mul,ttRadialFactor,mul_assoc]
  cases lower
  · exact ⟨hu.1.const_mul _,congrArg (c * ·) hu.2⟩
  · exact ⟨hu.1.comp_inv.const_mul _,congrArg (c * ·) ((integral_inv_eq_self u ρ).trans hu.2)⟩

theorem tt_radial_matrix_transform (ρ : Measure ℝˣ) [ρ.IsHaarMeasure]
    (hρ : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (h : ℕ) (hh : 2 ≤ h) (lower right : Bool) (t : ℝ) :
    let g := fun z : ℝ => charOne (z*t) *
      (∫ y, realProjector (2*h-1) (ttRadialTriangle lower right z y) ∂ρ)
    Integrable g ∧ (∫ z, g z) = ttRadialFactor h right * ttRadialGamma h *
      ttRadialAxis true h ((if lower then -1 else 1)*t) := by
  let ε : ℝ := if lower then -1 else 1
  have he : |ε| = 1 := by cases lower <;> simp [ε]
  intro g
  have hg : g = fun z => ttRadialFactor h right *
      (charOne (z*t) * ttRadialAxis false h (ε*z)) := by
    funext z
    unfold g
    rw [(tt_radial_matrix_average ρ hρ h hh lower right z).2,mul_left_comm]
  obtain ⟨hi,ht⟩ := tt_radial_axis_signed h hh ε he t
  rw [hg,integral_const_mul,ht,mul_assoc]
  exact ⟨hi.const_mul _,rfl⟩

/-- The scalar of (HT) in the manuscript normalization, including
the phase of the right Weyl translate. -/
theorem tt_radial_HT_factor (h : ℕ) (hh : 2 ≤ h) (right : Bool) :
    ttRadialFactor h right * ttRadialGamma h =
      (if right then Complex.I^(2*h) else 1) *
      ((↑(2*h-1:ℕ):ℂ)/(4*Real.pi) * (2^(2*h) / Complex.Gamma (↑(2*h:ℕ))) *
        Complex.Gamma (h:ℂ) * (2*Real.pi:ℂ)^h) := by
  have hp : 0 < (h:ℂ).re := by simp; omega
  have hb := Complex.Gamma_mul_Gamma_eq_betaIntegral hp hp
  have hn := Complex.Gamma_ne_zero_of_re_pos hp
  have hn' := Complex.Gamma_ne_zero_of_re_pos (show 0 < (h+h:ℂ).re by rw [Complex.add_re]; positivity)
  have hd : (↑((h-1).factorial):ℂ) = Complex.Gamma (h:ℂ) := by
    rw [← Complex.Gamma_nat_eq_factorial,← Nat.cast_succ,show (h-1).succ=h by omega]
  rw [ttRadialFactor,ttRealMass,ttRadialGamma,hd,freq,
    show (↑(2*h:ℕ):ℂ) = h+h by rw [← Nat.cast_add,two_mul],
    show Complex.betaIntegral h h = Complex.Gamma h * Complex.Gamma h / Complex.Gamma (h+h:ℂ)
      by rw [hb,mul_div_cancel_left₀ _ hn']]
  rw [← mul_div_assoc, div_eq_iff hn]
  ring

theorem tt_radial_axis_integrable (dual : Bool) (h : ℕ) (hh : 2 ≤ h)
    (ε : ℝ) (he : |ε| = 1) :
    Integrable (fun x : ℝ => ttRadialAxis dual h (ε*x)) := by
  have he' : ε ≠ 0 := by intro h0; simp [h0] at he
  refine (integrable_comp_mul_left_iff _ he').mpr ?_
  cases dual
  · rw [← funext (tt_radial_axis_direct h hh)]
    exact wt_transform_int (h-1) (by omega) (by simp)
  have hi : Integrable (wtFourierInput (h-1) 1) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      ((wt_laplace_int _ (wt_rate_pos (by simp : 0 < (1:ℂ).re))).const_mul _)
  have hc : ttRadialGamma h ≠ 0 := by
    unfold ttRadialGamma freq
    exact div_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  refine (hi.const_mul (ttRadialGamma h)⁻¹).congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [tt_radial_axis_laplace h hh,inv_mul_cancel_left₀ hc]

theorem tt_radial_test_integrable (ν : Measure Af) [SigmaFinite ν] [IsLocallyFiniteMeasure ν]
    (dual : Bool) (h : V → ℕ) (hh : ∀ j, 2 ≤ h j) (ε : V → ℝ) (he : ∀ j, |ε j| = 1)
    (f : Af → ℂ) (hf : Continuous f) (hs : HasCompactSupport f) :
    Continuous (ttRadialTest dual h ε f) ∧
      Integrable (ttRadialTest dual h ε f) (ttRadialAdditive ν) := by
  have hc : Continuous (ttRadialTest dual h ε f) :=
    (hf.comp continuous_snd).mul (continuous_finset_prod univ fun j _ =>
      (tt_radial_axis_continuous _ (hh j) dual).comp (continuous_const.mul
        ((continuous_apply j).comp upper_proj_continuous)))
  refine ⟨hc,(integrable_map_measure hc.aestronglyMeasurable
    tt_radial_chart_measurable.aemeasurable).mpr ?_⟩
  let Q := fun j x => ttRadialAxis dual (h j) (ε j*x)
  have hq : ∀ j, Integrable (Q j) := fun j => tt_radial_axis_integrable dual _ (hh j) _ (he j)
  refine (tt_radial_tensor ν f Q (hf.integrable_of_hasCompactSupport hs) hq).1.congr
    (Filter.Eventually.of_forall fun p => ?_)
  have hj (j : V) : realAxisCoord j (ttRadialChart p) = p.2 j :=
    (archCoord j).apply_symm_apply _
  simp only [Function.comp_apply,ttRadialTest,hj]
  rfl

end QuadraticTwists.Hilbert.Hecke
