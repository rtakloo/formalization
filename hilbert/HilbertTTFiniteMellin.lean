import HilbertMixedNormFactors
import HilbertTTBadDiagonal
import HilbertTTTriangularProduct
import HilbertTTRadialUniform

/-! §26, v1 lines 5952–5978. Reassemble the finite Euler product of
the unnormalized singular Mellin integrals. Absolute convergence
uses integrals of norms at the good places. The exceptional tests
are the original ones, and the multiplicative Haar measure is the
same for both integrations. The global unfolding is a separate step. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Filter Topology
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel mixedUnitCountable
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "I" => Ideal (𝓞 F)
local notation "dF" => localExponent (differentIdeal ℤ (𝓞 F))
variable (E : Finset (FinitePlace F))
  (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure]
  (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
  (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)

def ttFiniteIntegrand (a : I) (i j : Bool) (s : ℂ) (w : P) : fieldAt w → ℂ := fun x =>
  (if hw : w ∈ E then
    ttBadFourier w (ttSingularAverage w (ν w) (originalAt w (L w hw)) j i) x
  else
    ∫ z, mixedTraceChar w (x*z) * (∫ y, ttTriangularAt w j i (localExponent a w) z y
      ∂(ν w).map Units.val) ∂localHaar w.maximalIdeal) * (‖x‖:ℂ)^(1+s)

def ttFiniteIntegral (a : I) (i j : Bool) (s : ℂ) (w : P) : ℂ :=
  ∫ x, ttFiniteIntegrand E L ν a i j s w x ∂(ν w).map Units.val

include mass in
theorem tt_finite_bad_integrable (a : I) (i j : Bool) (s : ℂ) (hs : 0 < s.re)
    (w : P) (hw : w ∈ E) :
    Integrable (ttFiniteIntegrand E L ν a i j s w) ((ν w).map Units.val) := by
  let N := L w hw
  have hl : IsLocallyConstant (originalAt w N) :=
    N.B.smooth.1.comp_continuous (IsHomeomorph.homeomorph N.H.e N.homeo).continuous
  obtain ⟨_,hf,hc⟩ := tt_singular_average w (ν w) _ hl (original_regular w N).2 j i
  obtain ⟨ht,k,R,hk,hr⟩ := tt_bad_fourier_data w _ hf hc
  have hu : 0 < (1+s).re := by simp; linarith
  have hi := (tt_bad_extension_eq w _ ht hk hr s hu).1
  let g := ttFiniteIntegrand E L ν a i j s w
  have he (m : Measure (fieldAt w)) : Integrable g m ↔ IntegrableOn g ({0}ᶜ) m := by
    rw [← integrable_indicator_iff (measurableSet_singleton (0:fieldAt w)).compl]
    have hn : 1+s ≠ 0 := by intro h; rw [h] at hu; exact lt_irrefl _ hu
    have hz : g 0 = 0 := by simp [g,ttFiniteIntegrand,Complex.zero_cpow hn]
    have e : ({0}ᶜ : Set (fieldAt w)).indicator g = g := by
      funext x
      by_cases hx : x = 0 <;> simp [hx,hz]
    rw [e]
  rw [he,IntegrableOn,mixed_field_identification w (ν w) (mass w) _
    (tt_density_inv w) (tt_density_mass w)]
  apply Integrable.restrict
  unfold g ttFiniteIntegrand
  simpa only [g,ttFiniteIntegrand,dif_pos hw,N] using hi

include mass cover in
theorem tt_finite_good (a : I) (i j : Bool) (s : ℂ) (hs : 0 < s.re)
    (w : P) (hw : w ∉ E) :
    Integrable (ttFiniteIntegrand E L ν a i j s w) ((ν w).map Units.val) ∧
    ttFiniteIntegral E L ν a i j s w = ttTriangularIntegral ν a j i s w ∧
    (↑(∫ x, ‖ttFiniteIntegrand E L ν a i j s w x‖ ∂(ν w).map Units.val) : ℂ) =
      ttTriangularIntegral ν a j i (s.re:ℂ) w := by
  have h := mixed_trace_exact w
  rw [mixed_different_support E cover w hw] at h
  have hm : ((ν w).map Units.val) (unitShell w) = 1 := by
    rw [Measure.map_apply (mixed_unit_embedding (fieldAt w)).measurable
      (show MeasurableSet (unitShell w) from
        (isClosed_eq continuous_norm continuous_const).measurableSet)]
    exact mass w
  have inv := mixed_field_dilation ν w
  have hc := (conductor_character w h).1
  have hi := (tt_triangular_mellin w _ inv hm h hc j i (localExponent a w) s
    (by simp; linarith)).1
  unfold ttFiniteIntegral ttFiniteIntegrand ttTriangularIntegral
  simp only [ttFiniteIntegral,ttFiniteIntegrand,dif_neg hw,ttTriangularIntegral]
  refine ⟨hi,trivial,?_⟩
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  simp_rw [fun z => (tt_triangular_average w _ inv hm j i (localExponent a w) z).2]
  let z := ttUpperFourier w ((ν w).map Units.val) (mixedTraceChar w) (localExponent a w) x
  change (↑‖z * (‖x‖:ℂ)^(1+s)‖ : ℂ) = z * (‖x‖:ℂ)^(1+(s.re:ℂ))
  have he : (↑‖z‖:ℂ) = z := by
    unfold z
    rw [tt_upper_fourier w _ inv hm h hc]
    let q := (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
    let A := ∑ k ∈ range (localExponent a w+1), if ‖x‖ ≤ (q^k)⁻¹ then q^k else 0
    have ha : 0 ≤ A := sum_nonneg fun k _ => by split <;> positivity
    have hb : 0 ≤ shellWeight w (localExponent a w) := by unfold shellWeight; positivity
    have eh : (↑A:ℂ) = ∑ k ∈ range (localExponent a w+1),
        if ‖x‖ ≤ (q^k)⁻¹ then (↑(q^k):ℂ) else 0 := by simp [A,apply_ite]
    rw [← eh,← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ha hb)]
  rw [norm_mul,Complex.ofReal_mul,he,Complex.norm_cpow_eq_rpow_re_of_nonneg (norm_nonneg x)
    (by simp; linarith : (1+s).re ≠ 0),Complex.ofReal_cpow (norm_nonneg x)]
  simp

variable {X : ℝ} {a : Ideal (𝓞 F)}

omit [∀ w, (ν w).IsHaarMeasure] in
theorem tt_bad_factor_collect (a : I) (i j : Bool) (s : ℂ) :
    (∏ w ∈ E, (1-adjointPrimePower w (1+s))) *
      (∏ w ∈ E, ttFiniteIntegral E L ν a i j s w) =
    ttBadMellin E (ttExceptionalQuotient E mixedTraceChar L ν false) i j s := by
  rw [← prod_mul_distrib,← prod_attach E]
  unfold ttBadMellin
  apply prod_congr (by ext w; simp)
  intro w _
  simp only [ttFiniteIntegral,ttFiniteIntegrand,dif_pos w.property,ttExceptionalQuotient,
    ttBadFactor,ttDiagonalTest,Bool.false_eq_true,if_false,adjointPrimePower,Complex.ofReal_natCast]

include mass cover in
theorem tt_finite_product (ha : a ∈ awayIdeals (mixedPrimeSet E) X)
    (i j : Bool) (s : ℂ) (hs : 0 < s.re) :
    let f := ttFiniteIntegral E L ν a i j s
    (∀ w, Integrable (ttFiniteIntegrand E L ν a i j s w) ((ν w).map Units.val)) ∧
    Summable (fun w => ‖f w - 1‖) ∧
    Summable (fun w => |(∫ x, ‖ttFiniteIntegrand E L ν a i j s w x‖ ∂(ν w).map Units.val) - 1|) ∧
    HasProd f (ttDivisorMellin (mixedPrimeSet E) X a s * ttDeletedZeta (F:=F) ∅ (1+s) *
      ttBadMellin E (ttExceptionalQuotient E mixedTraceChar L ν false) i j s) := by
  intro f
  have h := tt_finite_good E L ν mass cover a i j s hs
  have hg := tt_triangular_product E ν (fun w _ => mass w) cover ha j i s hs
  have hr := tt_triangular_product E ν (fun w _ => mass w) cover ha j i (s.re:ℂ) (by simpa)
  refine ⟨fun w => ?_,(Finset.summable_compl_iff E).mp ?_,
    (Finset.summable_compl_iff E).mp ?_,?_⟩
  · by_cases hw : w ∈ E
    · exact tt_finite_bad_integrable E L ν mass a i j s hs w hw
    exact (h w hw).1
  · exact hg.1.congr fun w => by dsimp only; rw [← (h w.val w.property).2.1]
  · refine hr.1.congr fun w => ?_
    dsimp only
    rw [← (h w.val w.property).2.2,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
  rw [← tt_bad_factor_collect E L ν a,← mul_assoc]
  refine HasProd.compl_mul (s := (E : Set P)) (f := f) ?_ (E.hasProd f)
  exact hg.2.2.congr_fun fun w => (h w.val w.property).2.1

def ttFiniteStage (a : I) (i j : Bool) (s : ℂ) (T : Finset P)
    (y : ∀ w : T, (fieldAt w.val)ˣ) :=
  ∏ w : T, ttFiniteIntegrand E L ν a i j s w.val (y w)

include mass cover in
theorem tt_finite_stages (ha : a ∈ awayIdeals (mixedPrimeSet E) X)
    (i j : Bool) (s : ℂ) (hs : 0 < s.re) :
    let f := ttFiniteStage E L ν a i j s
    let μ := fun T : Finset P => Measure.pi (fun w : T => ν w.val)
    (∀ T, Integrable (f T) (μ T)) ∧
    (∃ C : ℝ, ∀ T, (∫ x, ‖f T x‖ ∂μ T) ≤ C) ∧
    Tendsto (fun T => ∫ x, f T x ∂μ T) atTop
      (𝓝 (ttDivisorMellin (mixedPrimeSet E) X a s * ttDeletedZeta (F:=F) ∅ (1+s) *
        ttBadMellin E (ttExceptionalQuotient E mixedTraceChar L ν false) i j s)) := by
  intro f μ
  let g := ttFiniteIntegrand E L ν a i j s
  let r := fun w : P => ∫ x, ‖g w x‖ ∂(ν w).map Units.val
  obtain ⟨hi,_,hr,hp⟩ := tt_finite_product E L ν mass cover ha i j s hs
  haveI : ∀ w, SigmaFinite (ν w) := fun w => mixed_finite_unit_sigma w (ν w)
  have he (T : Finset P) : Integrable (f T) (μ T) ∧
      (∫ x, f T x ∂μ T) = ∏ w ∈ T, ttFiniteIntegral E L ν a i j s w := by
    have H := mixed_pi_integral (ι:=↥T) (X:=fun w => (fieldAt w.val)ˣ)
      (fun w => ν w.val) (fun w x => g w.val x)
      (fun w => (mixed_unit_embedding _).integrable_map_iff.mp (hi w.val))
    refine ⟨H.1,H.2.trans ?_⟩
    rw [← prod_attach T]
    apply prod_congr (by ext w; simp)
    intro w _
    rw [ttFiniteIntegral,(mixed_unit_embedding _).integral_map]
  refine ⟨fun T => (he T).1,⟨Real.exp (∑' w, |r w - 1|),?_⟩,?_⟩
  · intro T
    have e : (∫ x, ‖f T x‖ ∂μ T) = ∏ w ∈ T, r w := by
      refine (mixed_pi_norm (ι:=↥T) (X:=fun w => (fieldAt w.val)ˣ)
        (fun w => ν w.val) (fun w x => g w.val x)).trans ?_
      rw [← prod_attach T]
      apply prod_congr (by ext w; simp)
      intro w _
      rw [show r w.val = _ from (mixed_unit_embedding _).integral_map
        (μ := ν w.val) (fun x => ‖g w.val x‖)]
    rw [e]
    refine le_trans ?_ (Real.exp_le_exp.mpr
      (hr.sum_le_tsum T (fun _ _ => abs_nonneg _)))
    rw [Real.exp_sum]
    apply prod_le_prod (fun w _ => integral_nonneg (fun _ => norm_nonneg _))
    intro w _
    have h := Real.add_one_le_exp |r w - 1|
    exact le_trans (by linarith [le_abs_self (r w - 1)]) h
  · simp_rw [fun T => (he T).2]
    exact hp

include mass cover in
/-- Reduce the radial factorization to unfolding against unnormalized
finite stages. Z is the regularized full zeta, specified only on the ray. -/
theorem tt_finite_radial (ha : a ∈ awayIdeals (mixedPrimeSet E) X)
    (Z : ℂ → ℂ) (n l : InfinitePlace F → ℕ) (J : Bool → Bool → ℝ → ℂ)
    (hz : ∀ᶠ x : ℝ in 𝓝[>] 0, Z x = x * ttDeletedZeta (F:=F) ∅ (1+x))
    (hu : ∀ i j : Bool, ∀ᶠ x : ℝ in 𝓝[>] 0,
      Tendsto (fun T : Finset P => ttGammaMellin n l (if i then archPhase n else 1) x *
        ∫ y, ttFiniteStage E L ν a i j x T y ∂Measure.pi (fun w : T => ν w.val))
          atTop (𝓝 (mellin (J i j) x))) :
    ttRadialFactorization E (ttExceptionalQuotient E mixedTraceChar L ν false) Z n l X a J := by
  intro i j
  filter_upwards [hz,hu i j,self_mem_nhdsWithin] with x hx ht hpos
  have hp : 0 < x := hpos
  have hn : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hl := (tt_finite_stages E L ν mass cover ha i j x (by simpa)).2.2
  rw [tendsto_nhds_unique ht (hl.const_mul _),hx,mul_div_cancel_left₀ _ hn]
  ring

end QuadraticTwists.Hilbert.Hecke
