import Mathlib.NumberTheory.NumberField.FinitePlaces
import Mathlib.Topology.Algebra.Field

/-! §6. Integral congruence representatives suffice for density of the
rational numbers in an adic completion. -/

namespace Manin

open IsDedekindDomain NumberField.RingOfIntegers.HeightOneSpectrum
open scoped NumberField NNReal

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem norm_le_of_ideal_pow {x : 𝓞 K} {n : ℕ} (hx : x ∈ v.asIdeal ^ n) :
    ‖algebraMap (𝓞 K) (v.adicCompletion K) x‖ ≤ (Ideal.absNorm v.asIdeal : ℝ)⁻¹ ^ n := by
  have hv := (v.intValuation_le_pow_iff_dvd x n).mpr (Ideal.dvd_span_singleton.mpr hx)
  have hn := (WithZeroMulInt.toNNReal_strictMono (one_lt_absNorm_nnreal v)).monotone hv
  change ‖NumberField.FinitePlace.embedding v (x : K)‖ ≤ _
  rw [NumberField.FinitePlace.norm_def_int]
  refine (NNReal.coe_le_coe.mpr hn).trans ?_
  rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.coe_ne_zero]
  change (((Ideal.absNorm v.asIdeal : ℝ≥0) ^ (-(n : ℤ)) : ℝ≥0) : ℝ) ≤ _
  rw [zpow_neg, zpow_natCast, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_natCast, inv_pow]

theorem rational_dense_of_congruences
    (h : ∀ x : 𝓞 K, ∀ n : ℕ, ∃ a : ℤ, x - (a : 𝓞 K) ∈ v.asIdeal ^ n) :
    DenseRange (algebraMap ℚ (v.adicCompletion K)) := by
  let L := (algebraMap ℚ (v.adicCompletion K)).fieldRange.topologicalClosure
  have hi (x : 𝓞 K) : algebraMap (𝓞 K) (v.adicCompletion K) x ∈ L := by
    change _ ∈ closure (Set.range (algebraMap ℚ (v.adicCompletion K)))
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    have hq : 1 < (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast one_lt_absNorm v
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hq)
    obtain ⟨a, ha⟩ := h x n
    refine ⟨(a : v.adicCompletion K), ⟨(a : ℚ), by rw [map_intCast]⟩, ?_⟩
    rw [dist_eq_norm, ← map_intCast (algebraMap (𝓞 K) (v.adicCompletion K)), ← map_sub]
    exact (norm_le_of_ideal_pow v ha).trans_lt hn
  have hd : DenseRange (NumberField.FinitePlace.embedding v) :=
    UniformSpace.Completion.denseRange_coe
  intro z
  change z ∈ L
  refine hd.induction_on z (show IsClosed (L : Set (v.adicCompletion K)) from isClosed_closure)
    (fun x => ?_)
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (x : K)
  rw [map_div₀]
  exact L.div_mem (hi a) (hi b)

end Manin
