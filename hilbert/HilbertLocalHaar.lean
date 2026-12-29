import HilbertCompletionResidue
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! Finite places. Properness and the unit-volume additive Haar measure
on the completed field. The different correction is separate. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing MeasureTheory WithZeroMulInt
open NumberField.RingOfIntegers.HeightOneSpectrum
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "Kv" => v.adicCompletion F
local notation "Ov" => v.adicCompletionIntegers F

theorem prime_norm (p : Ov) (hp : Valued.v (p:Kv) = Multiplicative.ofAdd (-1:ℤ)) :
    ‖(p:Kv)‖ = (Ideal.absNorm v.asIdeal:ℝ)⁻¹ := by
  change ((toNNReal (absNorm_ne_zero v) (Valued.v (p:Kv))):ℝ) = _
  rw [hp,toNNReal_neg_apply _ WithZero.coe_ne_zero]
  simp

def completionNorm : NontriviallyNormedField Kv where
  __ := inferInstanceAs (NormedField Kv)
  non_trivial := by
    obtain ⟨p,hp⟩ := completion_generator v
    refine ⟨(p:Kv)⁻¹,?_⟩
    rw [norm_inv,prime_norm v p hp,inv_inv]
    exact_mod_cast one_lt_absNorm v

set_option maxHeartbeats 800000 in
theorem completion_proper : ProperSpace Kv := by
  letI := completionNorm v
  apply Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField.mpr
  refine ⟨inferInstance,?_⟩
  have he : @Valued.integer Kv _ NNReal _ NormedField.toValued = (Ov).toSubring := by
    ext x
    exact Valued.integer.mem_iff.trans (completion_le v x)
  suffices H : ∀ A : Subring Kv, A = (Ov).toSubring → ∀ [IsLocalRing A],
      IsDiscreteValuationRing A ∧ Finite (A ⧸ maximalIdeal A) from H _ he
  intro A h
  subst A
  intro hA
  refine ⟨completion_dvr v,?_⟩
  apply Nat.finite_of_card_ne_zero
  change Nat.card (Ov ⧸ maximalIdeal Ov) ≠ 0
  rw [completion_card]
  exact (zero_lt_one.trans (one_lt_absNorm v)).ne'

def unitWindow : TopologicalSpace.PositiveCompacts Kv := by
  letI := completion_proper v
  refine ⟨⟨Metric.closedBall 0 1,isCompact_closedBall _ _⟩,0,?_⟩
  exact mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ zero_lt_one)

local instance localMeas : MeasurableSpace Kv := borel Kv
local instance localBorel : BorelSpace Kv := ⟨rfl⟩

def localHaar : Measure Kv := Measure.addHaarMeasure (unitWindow v)

theorem unit_mass : localHaar v (Ov : Set Kv) = 1 := by
  have e : (Ov : Set Kv) = ↑(unitWindow v) := by
    ext x
    change Valued.v x ≤ 1 ↔ x ∈ Metric.closedBall (0:Kv) 1
    rw [Metric.mem_closedBall,dist_zero_right,completion_le]
  rw [e,localHaar,Measure.addHaarMeasure_self]

end QuadraticTwists.Hilbert.Hecke
