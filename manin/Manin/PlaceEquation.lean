import Manin.PlaceEtale
import Manin.PlaceNorm

/-! Lemma 6.2. On the affine residue fiber, second reduction detects
first contact with a divisor and the absolute value of its equation.
The unit metric frame is evaluated on the whole fiber. -/
namespace Manin
open IsDedekindDomain IsLocalRing
open scoped NumberField

universe u₂
variable {K : Type u₂} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {ι A : Type u₂} [CommRing A]
variable [Algebra (MvPolynomial ι (v.adicCompletionIntegers K)) A] {g : A →+* (v.adicCompletionIntegers K) ⧸ maximalIdeal (v.adicCompletionIntegers K)}

theorem place_etale_frame (t : EtalePoint ι g) {a : A} (ha : g a ≠ 0) :
    ‖(t.hom a : v.adicCompletion K)‖ = 1 := by
  apply le_antisymm (Valued.toNormedField.norm_le_one_iff.mpr (t.hom a).property)
  apply le_of_not_gt
  intro h
  apply ha
  rw [← t.reduction, Ideal.Quotient.eq_zero_iff_mem]
  exact (Valuation.mem_maximalIdeal_iff (v.adicCompletion K) Valued.v).mpr
    (Valued.toNormedField.norm_lt_one_iff.mp h)

theorem place_etale_contact_norm (t : EtalePoint ι g) {a : A} (ha : g a = 0)
    (h₂ : (Ideal.Quotient.mk (maximalIdeal (v.adicCompletionIntegers K) ^ 2)).comp t.hom a ≠ 0) :
    ‖(t.hom a : v.adicCompletion K)‖ = (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
  obtain ⟨π,_,hk,hπ⟩ := place_uniformizer_valuation v
  apply place_order_one_norm v hπ hk
  · rw [← Ideal.mem_span_singleton,← hk,RingHom.mem_ker]
    exact (t.reduction a).trans ha
  · rw [ker_residue] at hk
    rw [RingHom.comp_apply,ne_eq,Ideal.Quotient.eq_zero_iff_mem] at h₂
    rw [← Ideal.mem_span_singleton,← Ideal.span_singleton_pow,← hk]
    exact h₂

theorem etale_equation_unit_change {O A : Type*} [CommRing O] [CommRing A]
    (I : Ideal O) (t : A →+* O) {a b u : A} (hu : IsUnit (t u)) (h : b = u * a) :
    (Ideal.Quotient.mk (I ^ 2)).comp t b = 0 ↔ (Ideal.Quotient.mk (I ^ 2)).comp t a = 0 := by
  rw [h,map_mul]
  constructor
  · intro he
    apply (hu.map (Ideal.Quotient.mk (I ^ 2))).mul_left_cancel
    rw [mul_zero]
    exact he
  · intro he
    rw [he,mul_zero]

end Manin
