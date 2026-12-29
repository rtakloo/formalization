import HilbertCompletionDVR
import HilbertResidueClear

/-! Identify the residue field of the completion with the global prime
quotient by approximation and denominator clearing at the other places. -/
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing WithZeroMulInt
open NumberField.RingOfIntegers.HeightOneSpectrum
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "Kv" => v.adicCompletion F
local notation "Ov" => v.adicCompletionIntegers F

theorem completion_lt (x : Kv) : ‖x‖ < 1 ↔ Valued.v x < 1 := by
  change ((toNNReal (absNorm_ne_zero v) (Valued.v x)):ℝ) < 1 ↔ _
  rw [NNReal.coe_lt_one,toNNReal_lt_one_iff (one_lt_absNorm_nnreal v)]

theorem completion_le (x : Kv) : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 := by
  change ((toNNReal (absNorm_ne_zero v) (Valued.v x)):ℝ) ≤ 1 ↔ _
  rw [NNReal.coe_le_one,toNNReal_le_one_iff (one_lt_absNorm_nnreal v)]

theorem residue_kernel (a : 𝓞 F) :
    algebraMap (𝓞 F) Ov a ∈ maximalIdeal Ov ↔ a ∈ v.asIdeal := by
  refine (Valuation.mem_maximalIdeal_iff Kv Valued.v).trans ?_
  change Valued.v (algebraMap (𝓞 F) Kv a) < 1 ↔ _
  rw [valuedAdicCompletion_eq_valuation,valuation_lt_one_iff_dvd,Ideal.dvd_span_singleton]

set_option maxHeartbeats 1200000 in
theorem residue_surj : Function.Surjective
    ((Ideal.Quotient.mk (maximalIdeal Ov)).comp (algebraMap (𝓞 F) Ov)) := by
  let π := Ideal.Quotient.mk (maximalIdeal Ov)
  let i := algebraMap (𝓞 F) Ov
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  have hd : DenseRange (FinitePlace.embedding v) := UniformSpace.Completion.denseRange_coe
  obtain ⟨k,hk⟩ := Metric.denseRange_iff.mp hd (x:Kv) 1 zero_lt_one
  rw [dist_eq_norm,completion_lt] at hk
  have hu : Valued.v (FinitePlace.embedding v k) ≤ 1 := by
    have h := Valued.v.map_sub (x:Kv) ((x:Kv) - FinitePlace.embedding v k)
    rw [sub_sub_cancel] at h
    exact h.trans (max_le x.property hk.le)
  let z : Ov := ⟨FinitePlace.embedding v k,hu⟩
  have ex : π x = π z := Ideal.Quotient.eq.mpr
    ((Valuation.mem_maximalIdeal_iff Kv Valued.v).mpr hk)
  obtain ⟨a,d,ha,hd'⟩ := clear_residue v (show F from k) ((completion_le v _).mpr hu)
  have ed : π (i d) = 1 := by
    rw [← map_one π,Ideal.Quotient.eq,← map_one i,← map_sub]
    exact (residue_kernel v _).mpr hd'
  have e : i d * z = i a := by
    apply Subtype.ext
    change FinitePlace.embedding v (d:F) * FinitePlace.embedding v k = FinitePlace.embedding v (a:F)
    rw [← map_mul]
    exact congrArg (FinitePlace.embedding v) ha
  refine ⟨a,?_⟩
  change π (i a) = π x
  rw [← e,map_mul,ed,one_mul,ex]

theorem completion_card :
    Nat.card (Ov ⧸ maximalIdeal Ov) = Ideal.absNorm v.asIdeal := by
  let f := (Ideal.Quotient.mk (maximalIdeal Ov)).comp (algebraMap (𝓞 F) Ov)
  have hk : RingHom.ker f = v.asIdeal := by
    ext a
    exact (RingHom.mem_ker.trans (Ideal.Quotient.eq_zero_iff_mem.trans (residue_kernel v a)))
  have e := (Ideal.quotEquivOfEq hk.symm).trans
    (RingHom.quotientKerEquivOfSurjective (residue_surj v))
  rw [← Nat.card_congr e.toEquiv,Ideal.absNorm_apply,Submodule.cardQuot_apply]

end QuadraticTwists.Hilbert.Hecke
