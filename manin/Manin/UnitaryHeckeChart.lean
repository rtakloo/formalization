import Manin.UnitaryHouseMatrixBox
import Manin.UnitaryHeckeEvaluation
import Mathlib.MeasureTheory.Measure.Count

/-! Provisional A171. arXiv:2612.37749v1, §31, lines 7152–7153 and 7343–7351.
In a fixed state, a counting chart for the quotient converts the arithmetic
bound for the number of representatives over each point to a measure bound.
The chart measure includes the fixed normalization for the state. -/

namespace Manin

open MeasureTheory NumberField Module

variable {G X Z : Type} [MeasurableSpace G] [MeasurableSpace X] [MeasurableSpace Z]
  [Countable Z] [MeasurableSingletonClass Z] {μ : Measure X} {dg : Measure G}

/-- Count only representatives in the chart. The counting identity is on the
source of the chart, and the bound on the number of lifts is pointwise. -/
theorem unitary_hecke_counting_chart (Ω : Set G) (π : G → X) (e : X × Z → G)
    (hΩ : MeasurableSet Ω) (hπ : Measurable π) (he : Measurable e)
    (hchart : dg.restrict Ω = ((μ.prod Measure.count).map e).restrict Ω)
    (hproj : ∀ x z, e (x, z) ∈ Ω → π (e (x, z)) = x)
    (hinj : ∀ x, Set.InjOn (fun z ↦ e (x, z)) {z | e (x, z) ∈ Ω})
    {L : ℝ} (hfiber : ∀ x, {u ∈ Ω | π u = x}.Finite ∧
      ({u ∈ Ω | π u = x}.ncard : ℝ) ≤ L) :
    (dg.restrict Ω).map π ≤ ENNReal.ofReal L • μ := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [Measure.map_apply hπ hs, hchart, Measure.restrict_apply (hπ hs),
    Measure.map_apply he ((hπ hs).inter hΩ), Measure.prod_apply (he ((hπ hs).inter hΩ)),
    Measure.smul_apply, smul_eq_mul, ← lintegral_indicator_const hs]
  apply lintegral_mono
  intro x
  let T := Prod.mk x ⁻¹' (e ⁻¹' (π ⁻¹' s ∩ Ω))
  let S := {u ∈ Ω | π u = x}
  have hmap : Set.MapsTo (fun z ↦ e (x, z)) T S :=
    fun z hz ↦ ⟨hz.2, hproj x z hz.2⟩
  have hsub : T ⊆ {z | e (x, z) ∈ Ω} := fun _ hz ↦ hz.2
  have hi := (hinj x).mono hsub
  have hS : S.Finite := (hfiber x).1
  have hT := hS.finite_of_encard_le (Set.encard_le_encard_of_injOn hmap hi)
  change Measure.count T ≤ s.indicator (fun _ ↦ ENNReal.ofReal L) x
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, Measure.count_apply_finite T hT,
      ← Set.ncard_eq_toFinset_card T hT, ← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    exact (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn _ hmap hi hS)).trans (hfiber x).2
  · have ht : T = ∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨z, hz⟩
      apply hx
      rw [← (hmap hz).2]
      exact hz.1
    rw [ht, Set.indicator_of_not_mem hx, measure_empty]

/-- The fixed multiplicative constant in the chart measure can be moved to the
Sobolev coefficient. This keeps the radius equal to one at the unit bound. -/
theorem unitary_hecke_chart_rescale (η : Measure X) {M : ℝ} (hM : 1 ≤ M)
    (f : X → ℝ) :
    unitaryHeckeL2 η f = Real.sqrt M *
      unitaryHeckeL2 ((ENNReal.ofReal M)⁻¹ • η) f := by
  have hpos : 0 < M := zero_lt_one.trans_le hM
  have hne := ENNReal.ofReal_ne_zero_iff.mpr hpos
  have he : ENNReal.ofReal M • ((ENNReal.ofReal M)⁻¹ • η) = η := by
    rw [smul_smul, ENNReal.mul_inv_cancel hne ENNReal.ofReal_ne_top, one_smul]
  conv_lhs => rw [← he]
  rw [unitaryHeckeL2, integral_smul_measure, ENNReal.toReal_ofReal hpos.le, smul_eq_mul,
    Real.sqrt_mul hpos.le]
  rfl

variable (F : Type*) [Field F] [NumberField F] (ι : Type*) [Fintype ι] [Group G]

/-- A common denominator and a quadratic house bound give a fixed chart
normalization and a power of the radius for the measure comparison in the
Hecke evaluation. All constants are chosen before the representative. -/
theorem unitary_hecke_house_chart (Γ : Subgroup G) (ρ : Γ → Matrix ι ι F)
    (hρ : Function.Injective ρ) {N : ℕ} (hN : 0 < N) {B : ℝ} (hB : 1 ≤ B)
    (hclear : ∀ γ : Γ, ∀ i j, ∃ y : 𝓞 F, algebraMap (𝓞 F) F y = (N : F) * ρ γ i j) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (R : ℝ), 1 ≤ R → ∀ (Ω : Set G) (g : G) (π : G → X)
      (e : X × Z → G),
      MeasurableSet Ω → Measurable π → Measurable e →
      dg.restrict Ω = ((μ.prod Measure.count).map e).restrict Ω →
      (∀ x z, e (x, z) ∈ Ω → π (e (x, z)) = x) →
      (∀ x, Set.InjOn (fun z ↦ e (x, z)) {z | e (x, z) ∈ Ω}) →
      (∀ u ∈ Ω, ∀ v ∈ Ω, π u = π v → g⁻¹ * (u⁻¹ * v) * g ∈ Γ) →
      (∀ u ∈ Ω, ∀ v ∈ Ω, ∀ γ : Γ, (γ : G) = g⁻¹ * (u⁻¹ * v) * g →
        ∀ i j, house (ρ γ i j) ≤ B * R ^ 2) →
      let η := (ENNReal.ofReal M)⁻¹ • (dg.restrict Ω).map π
      let d : ℕ := 2 * (finrank ℚ F * Fintype.card ι ^ 2)
      η ≤ ENNReal.ofReal (R ^ (d : ℝ)) • μ ∧
        ∀ f : X → ℝ, unitaryHeckeL2 ((dg.restrict Ω).map π) f =
          Real.sqrt M * unitaryHeckeL2 η f := by
  obtain ⟨M, hM, hcount⟩ := unitary_house_chart_multiplicity F ι Γ ρ hρ hN hB
  refine ⟨M, hM, fun R hR Ω g π e hΩ hπ he hchart hproj hinj hquot hhouse ↦ ?_⟩
  intro η d
  obtain ⟨_, hbound, hfiber⟩ := hcount R hR Ω g π hquot hclear hhouse
  have hmap := unitary_hecke_counting_chart Ω π e hΩ hπ he hchart hproj hinj
    (fun x ↦ ⟨(hfiber x).1, (Nat.cast_le.mpr (hfiber x).2).trans hbound⟩)
  refine ⟨?_, unitary_hecke_chart_rescale _ hM⟩
  have hpos : 0 < M := zero_lt_one.trans_le hM
  refine Measure.le_iff'.mpr fun s ↦ ?_
  rw [Real.rpow_natCast]
  simp only [η, Measure.smul_apply, smul_eq_mul]
  apply (mul_le_mul_left' (hmap s) _).trans
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_mul hpos.le, mul_assoc,
    ENNReal.inv_mul_cancel_left (ENNReal.ofReal_ne_zero_iff.mpr hpos) ENNReal.ofReal_ne_top]

end Manin
