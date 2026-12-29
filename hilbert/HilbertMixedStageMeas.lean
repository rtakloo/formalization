import HilbertMixedStagePullback
import HilbertMixedUnitContinuous

/-! §25. Measurability of the mixed test in finite-stage coordinates. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Oscillation
open scoped Classical
attribute [local instance] localMeas localBorel localProper mixedUnitBorel mixedUnitCountable
set_option maxHeartbeats 210000
set_option synthInstance.maxHeartbeats 200000

theorem mixed_real_raw_meas (n : ℕ) (he : Even (n+1)) (δ : Option ℝ) :
    Measurable (fun p : ℝˣ × ℝ => mixedRealRaw n δ (p.1.val,p.2)) := by
  have hm : Measurable (mixedRealJoint n δ) := by
    cases δ with
    | none => exact mixed_joint_meas n he none (Or.inl rfl)
    | some t => exact mixed_regular_meas n t
  have hv : Measurable (fun p : ℝˣ × ℝ => (p.1.val,p.2)) :=
    (Units.continuous_val.measurable.comp measurable_fst).prodMk measurable_snd
  have h : (fun p : ℝˣ × ℝ => mixedRealRaw n δ (p.1.val,p.2)) =
      fun p : ℝˣ × ℝ => mixedRealJoint n δ (p.1.val,p.2) * (Complex.ofReal (abs p.1.val)) := by
    funext p
    exact (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr p.1.ne_zero))).symm
  rw [h]
  have hu : Continuous (fun p : ℝˣ × ℝ => Complex.ofReal (abs p.1.val)) :=
    Complex.continuous_ofReal.comp (Units.continuous_val.comp continuous_fst).abs
  exact (hm.comp hv).mul hu.measurable

theorem mixed_stage_prod_meas {ι κ : Type} [Fintype ι] [Fintype κ]
    {X Y : ι → Type} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
    (f : ∀ i, X i × Y i → ℂ) (g : κ → ℝˣ × ℝ → ℂ)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ j, Measurable (g j)) :
    Measurable (fun y : (((∀ i, X i) × (κ → ℝˣ)) × ((∀ i, Y i) × (κ → ℝ))) =>
      (∏ i, f i (y.1.1 i,y.2.1 i)) * ∏ j, g j (y.1.2 j,y.2.2 j)) := by
  apply Measurable.mul
  · apply Finset.measurable_prod
    intro i _
    exact (hf i).comp (f := fun y : (((∀ i, X i) × (κ → ℝˣ)) × ((∀ i, Y i) × (κ → ℝ))) => (y.1.1 i,y.2.1 i)) (by fun_prop)
  apply Finset.measurable_prod
  intro j _
  exact (hg j).comp (f := fun y : (((∀ i, X i) × (κ → ℝˣ)) × ((∀ i, Y i) × (κ → ℝ))) => (y.1.2 j,y.2.2 j)) (by fun_prop)

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
variable (T E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  {S : Set (Ideal (𝓞 F))} {K : ℝ} (r : Places S K → ℕ)
  (n : InfinitePlace F → ℕ) (δ : Option F)

theorem mixed_stage_meas (hc : ∀ w, Continuous (τ w)) (he : ∀ j, Even (n j + 1)) :
    Measurable (mixedStageTest T E τ L r n δ) := by
  exact mixed_stage_prod_meas (ι := T) (κ := InfinitePlace F)
    (X := fun w => (fieldAt w.val)ˣ) (Y := fun w => fieldAt w.val)
    (fun w p => mixedTestAt E τ L r w.val (δ.map (FinitePlace.embedding w.val.maximalIdeal))
      (p.1.val,p.2))
    (fun j p => mixedRealRaw (n j) (δ.map (fun x => arch IsTotallyReal.isReal x j)) (p.1.val,p.2))
    (fun w => (mixed_unit_continuous E τ L r w.val (δ.map (FinitePlace.embedding w.val.maximalIdeal)) (hc w.val)).measurable)
    (fun j => mixed_real_raw_meas (n j) (he j) (δ.map (fun x => arch IsTotallyReal.isReal x j)))

end QuadraticTwists.Hilbert.Hecke
