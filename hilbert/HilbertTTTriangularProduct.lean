import HilbertTTGoodMellin
import HilbertTTShiftValuation
import HilbertMixedStageNorm
import HilbertMixedTraceExact
import HilbertMixedPrimeSet
import HilbertAdjointDirichletRatio

/-! §26, 5952–5960. Triangular Euler products on Re s > 0, for the trace
character and Haar mass one on the units. The finite correction uses the
actual ideal exponents, while every omitted good place retains its zeta factor. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel mixedUnitCountable
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "I" => Ideal (𝓞 F)
variable (E : Finset (FinitePlace F)) {X : ℝ}

def ttDeletedZeta (u : ℂ) : ℂ :=
  ∏' w : {w : P // w ∉ E}, (1-adjointPrimePower w.val u)⁻¹

theorem tt_deleted_zeta (u : ℂ) (hu : 1 < u.re) :
    ttDeletedZeta E u ≠ 0 ∧
    HasProd (fun w : {w : P // w ∉ E} => (1-adjointPrimePower w.val u)⁻¹) (ttDeletedZeta E u) ∧
    HasProd (fun w : P => (1-adjointPrimePower w u)⁻¹)
      (ttDeletedZeta E u * ∏ w ∈ E, (1-adjointPrimePower w u)⁻¹) := by
  obtain ⟨z,hz,hp,_⟩ := adjoint_zeta_product E u hu
  rw [show ttDeletedZeta E u = z from hp.tprod_eq]
  exact ⟨hz,hp,HasProd.compl_mul (s := (E : Set P))
    (f := fun w => (1-adjointPrimePower w u)⁻¹) hp (E.hasProd _)⟩

theorem tt_zeta_deviations (u : ℂ) (hu : 1 < u.re) :
    Summable (fun w : {w : P // w ∉ E} => ‖(1-adjointPrimePower w.val u)⁻¹ - 1‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (((good_norm_summable (F:=F) u.re hu).subtype (fun w => w ∉ E)).mul_left 2)
  intro w
  let q := (Ideal.absNorm w.val.maximalIdeal.asIdeal : ℝ)
  have hq : 2 ≤ q := by
    unfold q
    exact_mod_cast (show 2 ≤ Ideal.absNorm w.val.maximalIdeal.asIdeal from
      RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.val.maximalIdeal)
  let z := adjointPrimePower w.val u
  have he : ‖z‖ = q^(-u.re) := (adjoint_prime_decay w.val u hu).1
  have h : ‖z‖ ≤ 1/2 := by
    rw [he]
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ q)
      (by linarith : -u.re ≤ -1)).trans ?_
    rw [Real.rpow_neg (by linarith : 0 ≤ q),Real.rpow_one,one_div]
    exact inv_anti₀ (by norm_num) hq
  have hl : 1/2 ≤ ‖1-z‖ := by
    have ht := norm_sub_norm_le (1:ℂ) z
    rw [norm_one] at ht
    linarith
  have hn := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hl)
  change ‖(1-z)⁻¹ - 1‖ ≤ 2 * q^(-u.re)
  rw [show (1-z)⁻¹ - 1 = (1-z)⁻¹*z by field_simp,norm_mul,← he]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [norm_inv,inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hn)]
  linarith

def ttGoodPolynomial (a : I) (s : ℂ) (w : {w : P // w ∉ E}) : ℂ :=
  ttMellinFactor (Ideal.absNorm w.val.maximalIdeal.asIdeal) (localExponent a w.val) s

theorem tt_polynomial_support {a : I} (ha : a ∈ awayIdeals (mixedPrimeSet E) X) (s : ℂ) :
    ∃ T : Finset {w : P // w ∉ E}, (∀ w ∉ T, ttGoodPolynomial E a s w = 1) ∧
      (∏ w ∈ T, ttGoodPolynomial E a s w) = ttDivisorMellin (mixedPrimeSet E) X a s := by
  let f : Places (mixedPrimeSet E) X → {w : P // w ∉ E} := fun j =>
    ⟨goodPlace j,fun h => (Finset.disjoint_left.mp
      (good_disjoint E (fun w => (mixed_prime_mem E w).mpr) X)) h
        (mem_image.mpr ⟨j,mem_univ _,rfl⟩)⟩
  have hf : Function.Injective f := fun _ _ e => good_inj (congrArg Subtype.val e)
  refine ⟨univ.image f,?_,?_⟩
  · intro w hw
    obtain ⟨hn,hx,_⟩ := (awayIdeals_mem _).mp ha
    have ho : ttOmitted (mixedPrimeSet E) X w.val := by
      refine ⟨fun h => w.property ((mixed_prime_mem E _).mp h),?_⟩
      intro h
      obtain ⟨j,hj,he⟩ := mem_image.mp h
      exact hw (mem_image.mpr ⟨j,hj,Subtype.ext he⟩)
    simp [ttGoodPolynomial,tt_omitted_degree _ _ a hn hx w.val ho,ttMellinFactor,ttMellinSum]
  rw [prod_image hf.injOn,ttDivisorMellin]
  refine prod_congr rfl fun j _ => ?_
  change ttMellinFactor (Ideal.absNorm (goodPlace j).maximalIdeal.asIdeal)
    (localExponent a (goodPlace j)) s = _
  rw [show (goodPlace j).maximalIdeal.asIdeal = j.val from
    congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal (FinitePlace.maximalIdeal_mk (goodPrime j))]
  rfl

variable (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ)
  [∀ w, (ν w).IsHaarMeasure]

def ttTriangularIntegral (a : I) (lower weyl : Bool) (s : ℂ) (w : P) : ℂ :=
  let m := (ν w).map Units.val
  ∫ x, (∫ z, mixedTraceChar w (x*z) *
    (∫ y, ttTriangularAt w lower weyl (localExponent a w) z y ∂m)
      ∂localHaar w.maximalIdeal) * (‖x‖:ℂ)^(1+s) ∂m

variable (mass : ∀ w ∉ E, ν w (Units.val ⁻¹' unitShell w) = 1)
  (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
include mass cover

theorem tt_triangular_match (a : I) (lower weyl : Bool) (s : ℂ) (hs : 0 < s.re)
    (w : {w : P // w ∉ E}) :
    ttTriangularIntegral ν a lower weyl s w.val =
      ttGoodPolynomial E a s w * (1-adjointPrimePower w.val (1+s))⁻¹ := by
  have h := mixed_trace_exact w.val
  rw [mixed_different_support E cover w.val w.property] at h
  have hm : ((ν w.val).map Units.val) (unitShell w.val) = 1 := by
    rw [Measure.map_apply (mixed_unit_embedding (fieldAt w.val)).measurable
      (show MeasurableSet (unitShell w.val) from
        (isClosed_eq continuous_norm continuous_const).measurableSet)]
    exact mass _ w.property
  simpa only [ttTriangularIntegral,ttGoodPolynomial,adjointPrimePower,Complex.ofReal_natCast] using
    (tt_triangular_mellin w.val _ (mixed_field_dilation ν w.val) hm h
      (conductor_character w.val h).1 lower weyl (localExponent a w.val) s
      (by simp only [Complex.add_re,Complex.one_re]; linarith)).2

theorem tt_triangular_product {a : I} (ha : a ∈ awayIdeals (mixedPrimeSet E) X)
    (lower weyl : Bool) (s : ℂ) (hs : 0 < s.re) :
    let f := fun w : {w : P // w ∉ E} => ttTriangularIntegral ν a lower weyl s w.val
    Summable (fun w => ‖f w - 1‖) ∧
    HasProd f (ttDivisorMellin (mixedPrimeSet E) X a s * ttDeletedZeta E (1+s)) ∧
    HasProd f (ttDivisorMellin (mixedPrimeSet E) X a s * ttDeletedZeta (F:=F) ∅ (1+s) *
      ∏ w ∈ E, (1-adjointPrimePower w (1+s))) := by
  intro f
  have hu : 1 < (1+s).re := by simpa using hs
  obtain ⟨T,hT,he⟩ := tt_polynomial_support E ha s
  have hp := hasProd_prod_of_ne_finset_one hT
  rw [he] at hp
  obtain ⟨_,hz,hfull⟩ := tt_deleted_zeta E (1+s) hu
  have hprod : HasProd f (ttDivisorMellin (mixedPrimeSet E) X a s * ttDeletedZeta E (1+s)) :=
    (hp.mul hz).congr_fun (tt_triangular_match E ν mass cover a lower weyl s hs)
  refine ⟨?_,hprod,?_⟩
  · let g := fun w : {w : P // w ∉ E} => ‖(1-adjointPrimePower w.val (1+s))⁻¹ - 1‖
    have hd : Summable (fun w => ‖f w - 1‖ - g w) := by
      apply summable_of_ne_finset_zero (s := T)
      intro w hw
      simp [f,tt_triangular_match E ν mass cover a lower weyl s hs,hT w hw,g]
    simpa only [g,sub_add_cancel] using hd.add (tt_zeta_deviations E (1+s) hu)
  have hf := (tt_deleted_zeta (F:=F) ∅ (1+s) hu).2.2
  rw [prod_empty,mul_one] at hf
  have hn : (∏ w ∈ E, (1-adjointPrimePower w (1+s))) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun w _ => sub_ne_zero.mpr fun e => ?_
    have h := (adjoint_prime_decay w _ hu).2
    rw [← e,norm_one] at h
    exact lt_irrefl _ h
  rw [hf.unique hfull,prod_inv_distrib,← mul_assoc,inv_mul_cancel_right₀ hn]
  exact hprod

end QuadraticTwists.Hilbert.Hecke
