import Manin.LocalDigits

/-! Lemma 6.2. Compactness of the local integer ring from finite
residues and a principal maximal ideal. -/
namespace Manin
open IsDedekindDomain Set
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem place_integer_ball :
    range (v.adicCompletionIntegers K).subtype = Metric.closedBall 0 1 := by
  ext x
  rw [ValuationSubring.coe_subtype,Subtype.range_coe,Metric.mem_closedBall,dist_zero_right]
  exact (HeightOneSpectrum.mem_adicCompletionIntegers _ K v).trans
    Valued.toNormedField.norm_le_one_iff.symm

theorem place_compact_of_residue [Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K))]
    {π : v.adicCompletionIntegers K}
    (hk : RingHom.ker (IsLocalRing.residue (v.adicCompletionIntegers K)) = Ideal.span {π}) :
    CompactSpace (v.adicCompletionIntegers K) := by
  have hker (x : v.adicCompletionIntegers K) :
      IsLocalRing.residue _ x = 0 ↔ π ∣ x := by
    rw [← RingHom.mem_ker,hk,Ideal.mem_span_singleton]
  have hπ : ‖(v.adicCompletionIntegers K).subtype π‖ < 1 := by
    rw [Valued.toNormedField.norm_lt_one_iff]
    exact (Valuation.mem_maximalIdeal_iff (v.adicCompletion K) Valued.v).mp
      ((IsLocalRing.residue_eq_zero_iff π).mp ((hker π).mpr dvd_rfl))
  have h := local_integer_compact IsLocalRing.residue_surjective hker
    (v.adicCompletionIntegers K).subtype (place_integer_ball v) hπ
  rw [ValuationSubring.coe_subtype,Subtype.range_coe] at h
  exact isCompact_iff_compactSpace.mp h

end Manin
