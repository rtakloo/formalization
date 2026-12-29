import HilbertTTIntegralPrecision
import HilbertTTSphericalMass

/-! §27, v1 lines 6003–6016 and 6112–6123. A fixed compact projective
lift yields a finite cover by determinant shells. Overlap is harmless
for the integral of the norm. Each unit shell has mass one. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
attribute [local instance] localMeas localBorel localProper
set_option maxHeartbeats 1500000

theorem tt_regular_continuous (f : ProjectiveAt w → ℂ) (hf : Continuous f)
    (t : K) (ht : t ≠ 1) : Continuous (ttRegularValue w f t ht) := by
  unfold ttRegularValue
  apply hf.comp
  apply (continuous_quotient_mk' (s := scalarRel w)).comp
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  have ha : Continuous (fun p : Kˣ × Kˣ => (p.1 : K)) := Units.continuous_val.comp continuous_fst
  have hb : Continuous (fun p : Kˣ × Kˣ => (p.2 : K)) := Units.continuous_val.comp continuous_snd
  fin_cases i <;> fin_cases j
  · exact ha.mul hb
  · exact ha.mul continuous_const
  · exact hb
  · exact continuous_const

theorem tt_exceptional_mass (f : ProjectiveAt w → ℂ) (hf : Continuous f)
    (hc : HasCompactSupport f) :
    ∃ (D : Finset ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ (ν : Measure Kˣ) [ν.IsHaarMeasure], ν (Units.val ⁻¹' unitShell w) = 1 →
    ∀ (t : K) (ht : t ≠ 1) (A B : ℤ),
    Valued.v (t/(1-t)) = ttVal A → Valued.v (1+t/(1-t)) = ttVal B →
    Integrable (ttRegularValue w f t ht) (ν.prod ν) ∧
    (∫ p, ‖ttRegularValue w f t ht p‖ ∂ν.prod ν) ≤
      C * ∑ r ∈ D, (((r:ℤ)+A+1).toNat * ((r:ℤ)+B+1).toNat : ℝ) := by
  obtain ⟨T,hT⟩ := projective_fixed w f hf hc
  obtain ⟨D,hD⟩ := compact_cover w T.C T.compact T.invertible
  refine ⟨D,T.B,T.pos,?_⟩
  intro ν hν mass t ht A B hu hw
  letI : BorelSpace Kˣ := by
    constructor
    change MeasurableSpace.comap Units.val (localMeas _) = borel Kˣ
    rw [BorelSpace.measurable_eq (α := K), ← borel_comap,
      ← (Units.isEmbedding_val₀ (G₀ := K)).isInducing.eq_induced]
  letI : SecondCountableTopology Kˣ := Units.isEmbedding_val₀.secondCountableTopology
  letI : LocallyCompactSpace Kˣ :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := K)).locallyCompactSpace
  letI : (Valued.v : Valuation K (WithZero (Multiplicative ℤ))).IsDiscrete := by
    obtain ⟨p,hp⟩ := completion_generator w.maximalIdeal
    exact ⟨⟨p,hp⟩⟩
  have he : ttLayer (Valued.v : Valuation K (WithZero (Multiplicative ℤ))) 0 = Units.val ⁻¹' unitShell w := by
    ext a
    change Valued.v (a:K) = ttVal 0 ↔ ‖(a:K)‖ = 1
    simpa using (tt_norm_val w a 0).symm
  have hm : MeasurableSet (ttLayer (Valued.v : Valuation K (WithZero (Multiplicative ℤ))) 0) := by
    rw [he]
    exact (isClosed_eq continuous_norm continuous_const).measurableSet.preimage
      Units.continuous_val.measurable
  let U := fun r : ℕ => ttSupport Valued.v t (r:ℤ)
  let g := fun r : ℕ => (U r).indicator (fun _ => T.B)
  have hs (r : ℕ) := tt_support_mass Valued.v ht hu hw ν hm (he.symm ▸ mass) (r:ℤ)
  have hi (r : ℕ) (_ : r ∈ D) : Integrable (g r) (ν.prod ν) := by
    apply (integrable_indicator_iff (hs r).1).mpr
    exact integrableOn_const.mpr (Or.inr (by rw [(hs r).2]; exact ENNReal.natCast_lt_top _))
  have hbound (p : Kˣ × Kˣ) : ‖ttRegularValue w f t ht p‖ ≤ ∑ r ∈ D, g r p := by
    have hn (r : ℕ) (_ : r ∈ D) : 0 ≤ g r p :=
      Set.indicator_nonneg (fun _ _ => T.pos) _
    let M : InvertibleAt w := ⟨ttRegularMatrix t p, by
      rw [ttRegularMatrix_det]
      exact mul_ne_zero (mul_ne_zero p.1.ne_zero p.2.ne_zero) (sub_ne_zero.mpr ht.symm)⟩
    change ‖f (projAt w M)‖ ≤ _
    by_cases hz : f (projAt w M) = 0
    · rw [hz,norm_zero]; exact sum_nonneg hn
    obtain ⟨r,hr,h⟩ := hD M.val ((hT M).2 hz)
    have hp : p ∈ U r := (tt_matrix_support w M.val r).mp h
    refine (hT M).1.trans ?_
    simpa only [g,Set.indicator_of_mem hp] using single_le_sum (f := fun i => g i p) hn hr
  have hg := integrable_finset_sum D hi
  refine ⟨hg.mono' (tt_regular_continuous w f hf t ht).aestronglyMeasurable
    (Filter.Eventually.of_forall hbound),?_⟩
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    hg (Filter.Eventually.of_forall hbound)).trans_eq ?_
  rw [integral_finset_sum D hi,Finset.mul_sum]
  apply sum_congr rfl
  intro r _
  unfold g U
  rw [integral_indicator_const _ (hs r).1,Measure.real,(hs r).2,smul_eq_mul,mul_comm]
  simp

end QuadraticTwists.Hilbert.Hecke
