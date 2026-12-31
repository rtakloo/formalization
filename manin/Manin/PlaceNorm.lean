import Manin.PlaceCompact
import Manin.ContactTube

/-! Lemma 6.2. An element of first order has normalized absolute
value one over the residue cardinality, at any finite place. -/
namespace Manin
open IsDedekindDomain NumberField.RingOfIntegers.HeightOneSpectrum Multiplicative
open scoped NumberField NNReal

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {π : v.adicCompletionIntegers K}

theorem place_uniformizer_norm
    (hπ : Valued.v (π : v.adicCompletion K) = ofAdd (-1 : ℤ)) :
    ‖(π : v.adicCompletion K)‖ = (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
  change (WithZeroMulInt.toNNReal (absNorm_ne_zero v) (Valued.v (π : v.adicCompletion K)) : ℝ) = _
  rw [hπ,WithZeroMulInt.toNNReal_neg_apply _ WithZero.coe_ne_zero]
  change (((Ideal.absNorm v.asIdeal : ℝ≥0) ^ (-1 : ℤ) : ℝ≥0) : ℝ) = _
  rw [zpow_neg_one,NNReal.coe_inv,NNReal.coe_natCast]

theorem place_order_one_norm
    (hπ : Valued.v (π : v.adicCompletion K) = ofAdd (-1 : ℤ))
    (hk : RingHom.ker (IsLocalRing.residue (v.adicCompletionIntegers K)) = Ideal.span {π})
    {x : v.adicCompletionIntegers K} (hx : π ∣ x) (h2 : ¬ π ^ 2 ∣ x) :
    ‖(x : v.adicCompletion K)‖ = (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
  obtain ⟨y,rfl⟩ := hx
  have hny : ¬ π ∣ y := fun h => h2 (by rw [pow_two]; exact mul_dvd_mul_left π h)
  have hy : ‖(y : v.adicCompletion K)‖ = 1 := by
    apply le_antisymm (Valued.toNormedField.norm_le_one_iff.mpr y.property)
    apply le_of_not_gt
    intro h
    apply hny
    rw [← Ideal.mem_span_singleton,← hk,RingHom.mem_ker,IsLocalRing.residue_eq_zero_iff]
    exact (Valuation.mem_maximalIdeal_iff (v.adicCompletion K) Valued.v).mpr
      (Valued.toNormedField.norm_lt_one_iff.mp h)
  change ‖(π : v.adicCompletion K) * (y : v.adicCompletion K)‖ = _
  rw [norm_mul,hy,mul_one,place_uniformizer_norm v hπ]

end Manin
