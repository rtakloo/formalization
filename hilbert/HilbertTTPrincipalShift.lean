import HilbertTTShiftValuation
import Mathlib.RingTheory.DedekindDomain.Factorization

/-! §27, v1 lines 6131–6142. Compare the completed valuation with
the exponent of a principal fractional ideal, then cancel the class
ideal in the two shifted coordinates at every finite place. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain HeightOneSpectrum FractionalIdeal
open scoped nonZeroDivisors Classical
variable {F : Type} [Field F] [NumberField F]
local notation "R" => 𝓞 F
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
variable (w : FinitePlace F)
local notation "v" => w.maximalIdeal
local notation "e" => FinitePlace.embedding w.maximalIdeal
set_option maxHeartbeats 1000000

theorem tt_principal_val (x : F) (hx : x ≠ 0) :
    Valued.v (e x) = ttVal (FractionalIdeal.count F v (spanSingleton R⁰ x)) := by
  have he : Valued.v (e x) = w.maximalIdeal.valuation F x :=
    valuedAdicCompletion_eq_valuation' v x
  rw [he]
  obtain ⟨a,b,rfl⟩ := IsLocalization.mk'_surjective R⁰ x
  have ha : a ≠ 0 := by
    intro h
    apply hx
    rw [IsFractionRing.mk'_eq_div,h,map_zero,zero_div]
  have hf : spanSingleton R⁰ (IsLocalization.mk' F a b) =
      spanSingleton R⁰ ((algebraMap R F) b.val)⁻¹ * (↑(Ideal.span {a} : Ideal R) : J) := by
    rw [IsFractionRing.mk'_eq_div,div_eq_mul_inv,mul_comm,coeIdeal_span_singleton,
      spanSingleton_mul_spanSingleton]
  rw [count_well_defined F v (spanSingleton_ne_zero_iff.mpr hx) hf,
    valuation_of_mk',intValuation_apply,intValuation_apply,
    intValuationDef_if_neg _ ha,intValuationDef_if_neg _ (nonZeroDivisors.coe_ne_zero b),
    ← WithZero.coe_div,ttVal,WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  simp
  omega

variable {C I : Ideal (𝓞 F)} {α : F}

theorem tt_scaled_count (hc : C ≠ 0) (hi : I ≠ 0)
    (hg : spanSingleton R⁰ α = (↑(C*I) : J)) (x : F) (hx : x ≠ 0)
    (A : ℤ) (hv : Valued.v (e x) = ttVal A) :
    FractionalIdeal.count F v (spanSingleton R⁰ (α*x) / (C:J)) =
      (localExponent I w : ℤ) + A := by
  have he : (spanSingleton R⁰ (α*x) / (C:J)) = (I:J) * spanSingleton R⁰ x := by
    rw [← spanSingleton_mul_spanSingleton,hg,coeIdeal_mul,mul_assoc,mul_comm (C:J),
      mul_div_cancel_right₀ _ (coeIdeal_ne_zero.mpr hc)]
  have ha := (ttVal_eq _ _).mp ((tt_principal_val w x hx).symm.trans hv)
  rw [he,count_mul F v (coeIdeal_ne_zero.mpr hi) (spanSingleton_ne_zero_iff.mpr hx),
    count_coe F v hi,ha]
  rfl

theorem tt_principal_shift (hc : C ≠ 0) (hi : I ≠ 0)
    (hg : spanSingleton R⁰ α = (↑(C*I) : J)) (t : F) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (A B : ℤ) (hu : Valued.v (e (t/(1-t) : F)) = ttVal A)
    (hw : Valued.v (e (1+t/(1-t) : F)) = ttVal B) :
    let u := t/(1-t)
    FractionalIdeal.count F v (spanSingleton R⁰ (-α*u) / (C:J)) = (localExponent I w : ℤ)+A ∧
    FractionalIdeal.count F v (spanSingleton R⁰ (α*(1+u)) / (C:J)) = (localExponent I w : ℤ)+B := by
  intro u
  have hd := sub_ne_zero.mpr ht1.symm
  have hn : 1+u ≠ 0 := by
    rw [show 1+u = (1-t)⁻¹ by unfold u; field_simp]
    exact inv_ne_zero hd
  rw [neg_mul,← mul_neg]
  refine ⟨tt_scaled_count w hc hi hg (-u) (neg_ne_zero.mpr (div_ne_zero ht hd)) A ?_,
    tt_scaled_count w hc hi hg (1+u) hn B hw⟩
  rw [map_neg,Valuation.map_neg]
  exact hu

end QuadraticTwists.Hilbert.Hecke
