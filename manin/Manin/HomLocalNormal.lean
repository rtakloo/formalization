import Manin.HomLocalBall
import Manin.HomLocalProduct
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! Proposition 13.1, local measures. The additive Haar measure at a finite place with
vol(O_v) vol(D_v^(-1)) = 1, where D_v^(-1) = π^(-e) O_v and e is the exponent of the
different. The value is vol(O_v) = N(d_v)^(-1/2). No statement here uses a character. -/
namespace Manin
open IsDedekindDomain MeasureTheory TopologicalSpace
open scoped NumberField ENNReal

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- The fractional module π^(-e) O_v, with e the exponent of the different at v. -/
noncomputable def homLocalInverseDifferent : AddSubgroup (v.adicCompletion K) :=
  homLocalBall v (homLocalExponent v)

/-- The completion at a finite place is second countable. -/
theorem hom_local_second_countable : SecondCountableTopology (v.adicCompletion K) := by
  haveI : Countable K := (NumberField.integralBasis K).equivFun.injective.countable
  haveI : Countable (WithVal (v.valuation K)) := ‹Countable K›
  haveI : SeparableSpace (v.adicCompletion K) :=
    (UniformSpace.Completion.denseRange_coe (α := WithVal (v.valuation K))).separableSpace
      (UniformSpace.Completion.continuous_coe _)
  exact UniformSpace.secondCountable_of_separable (v.adicCompletion K)

/-- The completion at a finite place is locally compact. -/
theorem hom_local_locally_compact : LocallyCompactSpace (v.adicCompletion K) :=
  (hom_local_ball_compact v 0).locallyCompactSpace_of_mem_nhds_of_addGroup
    ((hom_local_ball_open v 0).mem_nhds (homLocalBall v 0).zero_mem)

/-- The local integers as a compact set with nonempty interior. -/
noncomputable def homLocalCompact : PositiveCompacts (v.adicCompletion K) where
  carrier := homLocalBall v 0
  isCompact' := hom_local_ball_compact v 0
  interior_nonempty' := by
    rw [(hom_local_ball_open v 0).interior_eq]
    exact ⟨0, (homLocalBall v 0).zero_mem⟩

/-- The square of the local volume is N(v)^(-e). -/
theorem hom_local_volume_sq :
    (Ideal.absNorm v.asIdeal : ℝ) ^ (homLocalExponent v : ℤ) *
      (homLocalVolume v * homLocalVolume v) = 1 := by
  have hN := hom_local_place_pos v
  rw [homLocalVolume, ← Real.rpow_add hN, zpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_add hN]
  ring_nf
  exact Real.rpow_zero _

variable [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)]

/-- The volume of π^(-e) O_v is N(v)^e times the volume of O_v. -/
theorem hom_local_inverse_different_measure (μ : Measure (v.adicCompletion K))
    [μ.IsAddHaarMeasure] : μ.real (homLocalInverseDifferent v) =
      (Ideal.absNorm v.asIdeal : ℝ) ^ homLocalExponent v *
        μ.real (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
  rw [homLocalInverseDifferent, hom_local_ball_measure, zpow_natCast]

/-- The relation vol(O_v) vol(D_v^(-1)) = 1 holds exactly when vol(O_v) = N(d_v)^(-1/2). -/
theorem hom_local_normal_iff (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure] :
    μ.real (v.adicCompletionIntegers K : Set (v.adicCompletion K)) *
      μ.real (homLocalInverseDifferent v) = 1 ↔
    μ.real (v.adicCompletionIntegers K : Set (v.adicCompletion K)) = homLocalVolume v := by
  have hp : 0 < μ.real (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    hom_local_ball_pos v μ 0
  have hV := hom_local_volume_pos v
  have hs := hom_local_volume_sq v
  have hN : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) ^ homLocalExponent v :=
    pow_pos (hom_local_place_pos v) _
  rw [zpow_natCast] at hs
  rw [hom_local_inverse_different_measure, mul_left_comm, ← hs, mul_right_inj' hN.ne']
  exact mul_self_inj hp.le hV.le

/-- There is exactly one additive Haar measure with vol(O_v) vol(D_v^(-1)) = 1. -/
theorem hom_local_normal_unique : ∃! μ : Measure (v.adicCompletion K), μ.IsAddHaarMeasure ∧
    μ.real (v.adicCompletionIntegers K : Set (v.adicCompletion K)) *
      μ.real (homLocalInverseDifferent v) = 1 := by
  haveI := hom_local_second_countable v
  haveI := hom_local_locally_compact v
  have hV := hom_local_volume_pos v
  let c := ENNReal.ofReal (homLocalVolume v)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr hV).ne'
  have hself : Measure.addHaarMeasure (homLocalCompact v)
      (v.adicCompletionIntegers K : Set (v.adicCompletion K)) = 1 :=
    Measure.addHaarMeasure_self (K₀ := homLocalCompact v)
  refine ⟨c • Measure.addHaarMeasure (homLocalCompact v), ?_, ?_⟩
  · haveI : (c • Measure.addHaarMeasure (homLocalCompact v)).IsAddHaarMeasure :=
      Measure.IsAddHaarMeasure.smul _ hc ENNReal.ofReal_ne_top
    refine ⟨this, (hom_local_normal_iff v _).mpr ?_⟩
    rw [measureReal_def, Measure.smul_apply, hself, smul_eq_mul, mul_one,
      ENNReal.toReal_ofReal hV.le]
  · rintro μ ⟨hμ, hn⟩
    haveI := hμ
    have h1 := (hom_local_normal_iff v μ).mp hn
    have h2 := Measure.addHaarMeasure_unique μ (homLocalCompact v)
    have h3 : μ (homLocalCompact v) = c := by
      have hf : μ (v.adicCompletionIntegers K : Set (v.adicCompletion K)) ≠ ∞ :=
        (hom_local_ball_compact v 0).measure_ne_top
      change μ (v.adicCompletionIntegers K : Set (v.adicCompletion K)) =
        ENNReal.ofReal (homLocalVolume v)
      rw [← h1, measureReal_def, ENNReal.ofReal_toReal hf]
    rw [h3] at h2
    exact h2

end Manin
