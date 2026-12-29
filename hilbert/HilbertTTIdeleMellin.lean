import HilbertTTRealOuter
import HilbertTTRadialLattice
import HilbertTTFiniteMellin
import HilbertTTRegularCylinder
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! §26, v1 lines 5892–5898, 5919–5922 and 5952–5978.
Exhaust the idèles by allowing arbitrary valuations on a growing
finite set. Outside it the local transforms are one on units.
The uniform L¹ bound from the finite Mellin calculation controls
the exhaustion, including when the signed limit vanishes. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Filter Topology
open scoped Classical ENNReal
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel mixedUnitCountable
  mixedIdeleMeas mixedIdeleBorel
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "I" => Ideal (𝓞 F)
local notation "U" => (AdeleRing (𝓞 F) F)ˣ
variable (E : Finset (FinitePlace F))
  (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure]
  (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
  (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)

omit [IsTotallyReal F] in
include mass cover in
theorem tt_finite_unit_tail {a : Ideal (𝓞 F)} (ha : a ≠ 0) (i j : Bool) (s : ℂ) :
    ∃ T : Finset P, ∀ w ∉ T, ∀ x : fieldAt w, ‖x‖ = 1 →
      ttFiniteIntegrand E L ν a i j s w x = 1 := by
  obtain ⟨S,hS,_⟩ := ideal_places ha
  refine ⟨E ∪ S,?_⟩
  intro w hw x hx
  simp only [mem_union,not_or] at hw
  have h := mixed_trace_exact w
  rw [mixed_different_support E cover w hw.1] at h
  have hm : ((ν w).map Units.val) (unitShell w) = 1 := by
    rw [Measure.map_apply (mixed_unit_embedding (fieldAt w)).measurable
      (show MeasurableSet (unitShell w) from
        (isClosed_eq continuous_norm continuous_const).measurableSet)]
    exact mass w
  have inv := mixed_field_dilation ν w
  rw [ttFiniteIntegrand,dif_neg hw.1,hS w hw.2,hx,Complex.ofReal_one,Complex.one_cpow,mul_one]
  simp_rw [fun z => (tt_triangular_average w _ inv hm j i 0 z).2]
  change ttUpperFourier w _ _ 0 x = 1
  rw [tt_upper_fourier w _ inv hm h (conductor_character w h).1]
  simp [hx,shellWeight]

def ttIdeleWeight (a : I) (i j : Bool) (s : ℂ) (G : V → ℝˣ → ℂ) (y : U) : ℂ :=
  (∏ᶠ w : P, ttFiniteIntegrand E L ν a i j s w (mellinFiniteUnit w y)) *
    ∏ v, G v (mellinRealUnit v y)

variable (ρ : Measure ℝˣ) [ρ.IsHaarMeasure] (μ : Measure (AdeleRing (𝓞 F) F)ˣ)
  [μ.IsHaarMeasure]
  (hm : μ (mixedIdeleStd F) = (∏ _v : InfinitePlace F, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))

omit [IsTotallyReal F] [μ.IsHaarMeasure] in
theorem tt_idele_cover (B : Finset P) :
    AECover μ atTop (fun T : Finset P => (mixedCylinder (B ∪ T) : Set U)) := by
  refine ⟨Eventually.of_forall fun y => ?_,fun _ => (mixed_cylinder_open _).measurableSet⟩
  let S := (mellinNorm_support y).toFinset
  filter_upwards [eventually_ge_atTop S] with T hT
  intro w hw
  by_contra h
  exact hw (mem_union.mpr (.inr (hT (by
    rw [Set.Finite.mem_toFinset]
    exact h))))

variable {X : ℝ} {a : Ideal (𝓞 F)}
include mass hm in
theorem tt_idele_stage (i j : Bool) (s : ℂ) (G : V → ℝˣ → ℂ)
    (hg : ∀ v, Integrable (G v) ρ) (T : Finset P)
    (hu : ∀ w ∉ T, ∀ x : fieldAt w, ‖x‖ = 1 → ttFiniteIntegrand E L ν a i j s w x = 1)
    (hi : Integrable (ttFiniteStage E L ν a i j s T) (Measure.pi (fun w : T => ν w.val))) :
    let f := ttIdeleWeight E L ν a i j s G
    let r := ttFiniteStage E L ν a i j s T
    let m := Measure.pi (fun w : T => ν w.val)
    IntegrableOn f (mixedCylinder T) μ ∧
      (∫ y in mixedCylinder T, f y ∂μ) = (∫ x, r x ∂m) * ∏ v, ∫ z, G v z ∂ρ ∧
      (∫ y in mixedCylinder T, ‖f y‖ ∂μ) = (∫ x, ‖r x‖ ∂m) * ∏ v, ∫ z, ‖G v z‖ ∂ρ := by
  intro f r m
  letI : ∀ w : T, SigmaFinite (ν w.val) := fun w => mixed_finite_unit_sigma w.val _
  letI : SigmaFinite ρ := mixed_real_unit_sigma _
  let b := Measure.pi (fun _ : V => ρ)
  let g := fun x : V → ℝˣ => ∏ v, G v (x v)
  let H := fun p : (∀ w : T, (fieldAt w.val)ˣ) × (V → ℝˣ) => r p.1 * g p.2
  obtain ⟨hg',hv⟩ := mixed_pi_integral (fun _ : V => ρ) G hg
  have hn := mixed_pi_norm (fun _ : V => ρ) G
  have hp := mixed_idele_projection T ν ρ μ mass hm
  have hM := (mixed_cylinder_open T).measurableSet
  have h : f =ᵐ[μ.restrict (mixedCylinder T)] H ∘ mixedIdeleProj T := by
    filter_upwards [ae_restrict_mem hM] with y hy
    unfold f ttIdeleWeight
    rw [finprod_eq_prod_of_mulSupport_subset _ (s:=T) ?_,← prod_coe_sort T]
    · rfl
    intro w hw
    exact by_contra fun h => hw (hu w h _ (hy w h))
  have hH : Integrable H (m.prod b) := hi.mul_prod hg'
  have hmap {k : (∀ w : T, (fieldAt w.val)ˣ) × (V → ℝˣ) → ℂ} (hk : Integrable k (m.prod b)) :
      (∫ y in mixedCylinder T, k (mixedIdeleProj T y) ∂μ) = ∫ x, k x ∂m.prod b := by
    have ht := hk.aestronglyMeasurable
    rw [← hp.map_eq] at ht
    exact (integral_map hp.measurable.aemeasurable ht).symm.trans (by rw [hp.map_eq])
  refine ⟨((hp.integrable_comp hH.aestronglyMeasurable).mpr hH).congr h.symm,?_,?_⟩
  · refine (integral_congr_ae h).trans ((hmap hH).trans ?_)
    rw [show (∫ p, H p ∂m.prod b) = _ from integral_prod_mul r g]
    exact congrArg (_ * ·) hv
  have he : (fun y => ‖f y‖) =ᵐ[μ.restrict (mixedCylinder T)] fun y => ‖H (mixedIdeleProj T y)‖ :=
    h.mono fun _ e => congrArg norm e
  refine (integral_congr_ae he).trans ?_
  have ht : AEStronglyMeasurable (fun p => ‖H p‖) (m.prod b) := hH.norm.aestronglyMeasurable
  rw [← hp.map_eq] at ht
  refine (integral_map hp.measurable.aemeasurable ht).symm.trans ?_
  rw [hp.map_eq]
  simp only [H,norm_mul]
  rw [integral_prod_mul (fun x => ‖r x‖) (fun y => ‖g y‖)]
  exact congrArg (_ * ·) hn

variable [Countable F]

include mass cover hm in
theorem tt_idele_product (ha : a ∈ awayIdeals (mixedPrimeSet E) X)
    (i j : Bool) (s : ℂ) (hs : 0 < s.re) (G : V → ℝˣ → ℂ)
    (hg : ∀ v, Integrable (G v) ρ) :
    let f := ttIdeleWeight E L ν a i j s G
    Integrable f μ ∧
    (∫ y, f y ∂μ) = ttDivisorMellin (mixedPrimeSet E) X a s * ttDeletedZeta (F:=F) ∅ (1+s) *
      ttBadMellin E (ttExceptionalQuotient E mixedTraceChar L ν false) i j s *
        ∏ v, ∫ z, G v z ∂ρ := by
  intro f
  letI : Countable P := finite_places_countable F
  obtain ⟨B,hB⟩ := tt_finite_unit_tail E L ν mass cover ((awayIdeals_mem _).mp ha).1 i j s
  obtain ⟨hi,⟨C,hC⟩,ht⟩ := tt_finite_stages E L ν mass cover ha i j s hs
  have hc := tt_idele_cover μ B
  have h (T : Finset P) := tt_idele_stage E L ν mass ρ μ hm i j s G hg (B ∪ T)
    (fun w hw => hB w (fun h => hw (mem_union.mpr (.inl h)))) (hi (B ∪ T))
  have hf : Integrable f μ := by
    refine hc.integrable_of_integral_norm_bounded (C * ∏ v, ∫ z, ‖G v z‖ ∂ρ)
      (fun T => (h T).1) (Eventually.of_forall fun T => ?_)
    exact (h T).2.2.trans_le (mul_le_mul_of_nonneg_right (hC (B ∪ T))
      (prod_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _))
  have he : Tendsto (fun T : Finset P => B ∪ T) atTop atTop :=
    tendsto_atTop_mono (fun _ => subset_union_right) tendsto_id
  refine ⟨hf,tendsto_nhds_unique (hc.integral_tendsto_of_countably_generated hf) ?_⟩
  exact ((ht.comp he).mul_const _).congr' (Eventually.of_forall fun T => (h T).2.1.symm)

def ttHTReal (n l : ℕ) (i j : Bool) (x : ℝˣ) :=
  (if i then Complex.I^(n+1) else 1) * ttGammaMass n l *
    ((↑(2*Real.pi:ℝ):ℂ)^l / Complex.Gamma l) *
    ttRadialAxis true l ((if j then -1 else 1)*(x:ℝ))

variable (hρ : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
include hρ in
theorem tt_ht_integral (n l : ℕ) (hl : 2 ≤ l) (i j : Bool) (s : ℂ) (hs : 0 < s.re) :
    let g := fun x : ℝˣ => ttHTReal n l i j x * (↑‖x.val‖:ℂ)^(1+s)
    Integrable g ρ ∧ (∫ x, g x ∂ρ) =
      (if i then Complex.I^(n+1) else 1) * (ttGammaMass n l * ttGammaRatio l s) := by
  intro g
  let b := (↑(2*Real.pi:ℝ):ℂ)
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hp : 0 < ((l:ℂ)+s).re := by simp; positivity
  let W := fun t : ℝ => lowestWhittaker l t * (↑|t|:ℂ)^s
  have hw : (∫ x : ℝˣ, W x.val ∂ρ) = Complex.Gamma (l+s) / b^((l:ℂ)+s) :=
    (tt_real_density ρ hρ W).trans (mellinReal l s hp).2
  let u : ℝˣ := if j then -1 else 1
  let V' := fun x : ℝˣ => W (u*x).val
  have hv : (∫ x, V' x ∂ρ) = Complex.Gamma (l+s) / b^((l:ℂ)+s) :=
    (integral_mul_left_eq_self (μ:=ρ) (fun x : ℝˣ => W x.val) u).trans hw
  have hi : Integrable V' ρ := Integrable.of_integral_ne_zero
    (hv.trans_ne (div_ne_zero (Complex.Gamma_ne_zero_of_re_pos hp)
      (Complex.cpow_ne_zero_iff.mpr (.inl hb))))
  let c := (if i then Complex.I^(n+1) else 1) * ttGammaMass n l * (b^l / Complex.Gamma l)
  have he : g = fun x => c * V' x := by
    funext x
    have h1 : (if j then -1 else 1) * (x:ℝ) = (u*x).val := by cases j <;> simp [u]
    have h2 : ‖x.val‖ = |(u*x).val| := by cases j <;> simp [u]
    unfold g ttHTReal V' W
    rw [h1,h2,mul_assoc]
    apply congrArg (c * ·)
    unfold ttRadialAxis lowestWhittaker
    simp only [if_true]
    split
    · rename_i ht
      rw [abs_of_pos ht,Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne'),
        Complex.cpow_one,show -(2*Real.pi) = -2*Real.pi by ring]
      conv_rhs => rw [show (u*x).val^l = (u*x).val^(l-1) * (u*x).val by
        rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
      push_cast
      ring
    simp
  rw [he,integral_const_mul,hv,Complex.cpow_add _ _ hb,Complex.cpow_natCast]
  refine ⟨hi.const_mul _,?_⟩
  unfold c ttGammaRatio
  change _ = _ * (_ * (_ / b^s))
  have hn := pow_ne_zero l hb
  have hs' : b^s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hb)
  have hl' := Complex.Gamma_ne_zero_of_re_pos (show 0 < (l:ℂ).re by simp; omega)
  field_simp
  all_goals ring

include mass cover in
omit [Countable F] in
theorem tt_idele_separate (ha : a ≠ 0) (i j : Bool) (s : ℂ) (G : V → ℝˣ → ℂ) (y : U) :
    ttIdeleWeight E L ν a i j (-1) G y * (mellinNorm y:ℂ)^(1+s) =
    ttIdeleWeight E L ν a i j s
      (fun v x => G v x * (↑‖x.val‖:ℂ)^(1+s)) y := by
  obtain ⟨B,hB⟩ := tt_finite_unit_tail E L ν mass cover ha i j (-1)
  obtain ⟨D,hD⟩ := tt_finite_unit_tail E L ν mass cover ha i j s
  let T := B ∪ D ∪ (mellinNorm_support y).toFinset
  have hT (w : P) (hw : w ∉ T) : ‖(mellinFiniteUnit w y).val‖ = 1 := by
    by_contra h
    exact hw (mem_union.mpr (.inr (((mellinNorm_support y).mem_toFinset).mpr h)))
  have hn : (Function.mulSupport fun w : P => ‖finiteAxisCoord w y.val‖) ⊆ (T:Set P) :=
    fun w hw => mem_union.mpr (.inr (((mellinNorm_support y).mem_toFinset).mpr hw))
  have e (z : ℂ) (hz : ∀ w ∉ T, ∀ x : fieldAt w, ‖x‖ = 1 →
      ttFiniteIntegrand E L ν a i j z w x = 1) :
      (∏ᶠ w : P, ttFiniteIntegrand E L ν a i j z w (mellinFiniteUnit w y)) =
      ∏ w ∈ T, ttFiniteIntegrand E L ν a i j z w (mellinFiniteUnit w y) := by
    apply finprod_eq_prod_of_mulSupport_subset
    exact fun w hw => by_contra fun h => hw (hz w h _ (hT w h))
  rw [ttIdeleWeight,ttIdeleWeight,e (-1) (fun w hw => hB w
    (fun h => hw (mem_union.mpr (.inl (mem_union.mpr (.inl h)))))),
    e s (fun w hw => hD w (fun h => hw (mem_union.mpr (.inl (mem_union.mpr (.inr h)))))),
    mellinNorm,finprod_eq_prod_of_mulSupport_subset _ hn,Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (prod_nonneg fun _ _ => norm_nonneg _)
      (prod_nonneg fun _ _ => norm_nonneg _)]
  rw [← mellin_cpow_prod univ (fun v => ‖realAxisCoord v y.val‖) (fun _ => norm_nonneg _),
    ← mellin_cpow_prod T (fun w => ‖finiteAxisCoord w y.val‖) (fun _ => norm_nonneg _)]
  have hf (w : P) : ttFiniteIntegrand E L ν a i j s w (mellinFiniteUnit w y) =
      ttFiniteIntegrand E L ν a i j (-1) w (mellinFiniteUnit w y) *
        (↑‖finiteAxisCoord w y.val‖:ℂ)^(1+s) := by
    simp only [ttFiniteIntegrand,add_neg_cancel,Complex.cpow_zero,mul_one]
    rfl
  simp_rw [hf]
  rw [prod_mul_distrib,prod_mul_distrib]
  change _ * _ * (_ * _) = (_ * _) * (_ * ∏ v : V, (↑‖realAxisCoord v y.val‖:ℂ)^(1+s))
  ring

/-- The test on idèles specified by the separate local Fourier formulas.
The parameter −1 in ttFiniteIntegrand removes the norm power. -/
def ttHTProduct (a : I) (n l : V → ℕ) (i j : Bool) :=
  ttIdeleWeight E L ν a i j (-1) (fun v => ttHTReal (n v) (l v) i j)

include mass cover hm hρ in
theorem tt_idele_mellin (ha : a ∈ awayIdeals (mixedPrimeSet E) X)
    (n l : V → ℕ) (hl : ∀ v, 2 ≤ l v) (i j : Bool) (s : ℂ) (hs : 0 < s.re) :
    let f := fun y => ttHTProduct E L ν a n l i j y * (mellinNorm y:ℂ)^(1+s)
    Integrable f μ ∧
    (∫ y, f y ∂μ) = ttDeletedZeta (F:=F) ∅ (1+s) *
      ttGammaMellin n l (if i then archPhase n else 1) s *
      ttDivisorMellin (mixedPrimeSet E) X a s *
      ttBadMellin E (ttExceptionalQuotient E mixedTraceChar L ν false) i j s := by
  intro f
  let G := fun v (x : ℝˣ) => ttHTReal (n v) (l v) i j x * (↑‖x.val‖:ℂ)^(1+s)
  have he : f = ttIdeleWeight E L ν a i j s G :=
    funext (tt_idele_separate E L ν mass cover ((awayIdeals_mem _).mp ha).1 i j s _)
  have ht (v : V) := tt_ht_integral ρ hρ (n v) (l v) (hl v) i j s hs
  obtain ⟨hi,hv⟩ := tt_idele_product E L ν mass cover ρ μ hm ha i j s hs G
    (fun v => (ht v).1)
  rw [he,hv]
  refine ⟨hi,?_⟩
  have hg : (∏ v, ∫ z, G v z ∂ρ) = ttGammaMellin n l (if i then archPhase n else 1) s := by
    refine (prod_congr rfl (fun v _ => (ht v).2)).trans ?_
    rw [prod_mul_distrib,ttGammaMellin]
    cases i <;> simp [archPhase]
  rw [hg]
  ring

include mass cover hm hρ in
theorem tt_idele_radial (ha : a ∈ awayIdeals (mixedPrimeSet E) X)
    (n l : V → ℕ) (hl : ∀ v, 2 ≤ l v) (Z : ℂ → ℂ) (J : Bool → Bool → ℝ → ℂ)
    (hz : ∀ᶠ x : ℝ in 𝓝[>] 0, Z x = x * ttDeletedZeta (F:=F) ∅ (1+x))
    (hu : ∀ i j : Bool, ∀ᶠ x : ℝ in 𝓝[>] 0,
      mellin (J i j) x = ∫ y, ttHTProduct E L ν a n l i j y * (mellinNorm y:ℂ)^(1+(x:ℂ)) ∂μ) :
    ttRadialFactorization E (ttExceptionalQuotient E mixedTraceChar L ν false) Z n l X a J := by
  intro i j
  filter_upwards [hz,hu i j,self_mem_nhdsWithin] with x hx ht hpos
  have hp : 0 < x := hpos
  have hn : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [hx,mul_div_cancel_left₀ _ hn,ht]
  exact (tt_idele_mellin E L ν mass cover ρ μ hm hρ ha n l hl i j x (by simpa)).2

end QuadraticTwists.Hilbert.Hecke
