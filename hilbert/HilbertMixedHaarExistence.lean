import HilbertMixedAdeleIntegral
import HilbertMixedBoxCalibration
import HilbertRealUnitWindowMass

/-! §25, v1 lines 5673–5766. Construct all normalizations used in the
geometric mixed trace. Compactness on idèles uses both coordinates
of the closed graph of inversion. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical ENNReal
attribute [local instance] localMeas localBorel localProper mixedUnitBorel mixedUnitCountable
  mixedIdeleMeas mixedIdeleBorel adelicMeas adelicBorel
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem mixed_scale_haar {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (U : Set G)
    (ho : IsOpen U) (hn : U.Nonempty) (hu : Measure.haar U ≠ ∞)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hf : c ≠ ∞) :
    ∃ μ : Measure G, μ.IsHaarMeasure ∧ μ U = c := by
  let m : Measure G := Measure.haar
  have hp : m U ≠ 0 := (ho.measure_pos m hn).ne'
  refine ⟨(c * (m U)⁻¹) • m,Measure.IsHaarMeasure.smul m
    (mul_ne_zero hc (ENNReal.inv_ne_zero.mpr hu))
    (ENNReal.mul_ne_top hf (ENNReal.inv_ne_top.mpr hp)),?_⟩
  rw [Measure.smul_apply,smul_eq_mul,mul_assoc,ENNReal.inv_mul_cancel hp hu,mul_one]

variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "A" => AdeleRing (𝓞 F) F

theorem mixed_local_haar_exists (w : P) :
    ∃ ν : Measure (fieldAt w)ˣ, ν.IsHaarMeasure ∧ ν (Units.val ⁻¹' unitShell w) = 1 := by
  letI : LocallyCompactSpace (fieldAt w)ˣ :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := fieldAt w)).locallyCompactSpace
  let U := (Units.val : (fieldAt w)ˣ → fieldAt w) ⁻¹' unitShell w
  have ho : IsOpen U := by
    apply IsOpen.preimage Units.continuous_val
    rw [shell_diff]
    exact (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).sdiff Metric.isClosed_closedBall
  have hu : IsCompact U := by
    unfold U
    rw [Units.isEmbedding_val₀.isCompact_iff,Set.image_preimage_eq_of_subset]
    · change IsCompact {z : fieldAt w | ‖z‖ = 1}
      simpa [Metric.sphere,dist_zero_right] using isCompact_sphere (0:fieldAt w) 1
    intro x hx
    change ‖x‖ = 1 at hx
    exact ⟨Units.mk0 x (by intro he; simp [he] at hx),rfl⟩
  exact mixed_scale_haar U ho ⟨1,show ‖(1:fieldAt w)‖ = 1 from norm_one⟩
    hu.measure_lt_top.ne one_ne_zero ENNReal.one_ne_top

variable (F) [IsTotallyReal F]

theorem mixed_idele_box_bounds (μ : Measure Aˣ) [μ.IsHaarMeasure] :
    μ (mixedIdeleStd F) ≠ 0 ∧ μ (mixedIdeleStd F) ≠ ∞ := by
  let T : Finset P := ∅
  have ho : IsOpen (mixedIdeleStd F) := by
    rw [← mixed_window_preimage T]
    exact ((mixed_window_open T).preimage (mixed_idele_continuous T)).inter (mixed_cylinder_open T)
  have hn : (mixedIdeleStd F).Nonempty := by
    let u := Units.mk0 (3/2:ℝ) (by norm_num)
    obtain ⟨x,hx,hy⟩ := mixed_idele_lift T (1,fun _ => u)
    rw [← mixed_window_preimage T]
    refine ⟨x,?_,hx⟩
    rw [Set.mem_preimage,hy]
    exact ⟨fun w _ => show ‖(1:fieldAt w.val)‖ = 1 from norm_one,
      fun _ _ => show (3/2:ℝ) ∈ Set.Ioo 1 2 by norm_num⟩
  refine ⟨(ho.measure_pos μ hn).ne',?_⟩
  letI : T2Space A := by
    unfold AdeleRing InfiniteAdeleRing IsDedekindDomain.FiniteAdeleRing
    infer_instance
  let arch := fun y : V → ℝ => (fun j => (archCoord j).symm (y j) : InfiniteAdeleRing F)
  have hc : Continuous arch := continuous_pi fun j =>
    (InfinitePlace.Completion.isometryEquivRealOfIsReal (IsTotallyReal.isReal j)).symm.continuous.comp
      (continuous_apply j)
  have hl := (isCompact_univ_pi (fun _ : V => isCompact_Icc (a := (0:ℝ)) (b := 2))).image hc
  have hg := hl.prod (integral_compact F)
  have hk := (mixed_units_closed (M := A)).isCompact_preimage (hg.prod hg)
  refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_) hk.measure_lt_top)
  rintro x ⟨hf,hr⟩
  have aux (z : Aˣ) (h1 : ∀ w : P, ‖(mellinFiniteUnit w z).val‖ = 1)
      (h2 : ∀ j : V, (mellinRealUnit j z).val ∈ Set.Icc (0:ℝ) 2) :
      z.val ∈ (arch '' (Set.univ.pi fun _ : V => Set.Icc (0:ℝ) 2)) ×ˢ integralAdeles F := by
    refine ⟨⟨fun j => archCoord j (z.val.1 j),fun j _ => h2 j,?_⟩,?_⟩
    · exact funext fun j => (archCoord j).symm_apply_apply _
    intro v
    have ha (w : P) := (completion_le w.maximalIdeal (z.val.2 w.maximalIdeal)).mp (h1 w).le
    exact Eq.mp (congrArg (fun q : IsDedekindDomain.HeightOneSpectrum (𝓞 F) =>
      z.val.2 q ∈ q.adicCompletionIntegers F) (FinitePlace.maximalIdeal_mk v)) (ha (FinitePlace.mk v))
  refine ⟨aux x hf (fun j => ⟨zero_le_one.trans (hr j).1.le,(hr j).2.le⟩),aux x⁻¹ ?_ ?_⟩
  · intro w
    change ‖((mellinFiniteUnit w x)⁻¹).val‖ = 1
    rw [Units.val_inv_eq_inv_val,norm_inv,hf,inv_one]
  intro j
  change ((mellinRealUnit j x)⁻¹).val ∈ Set.Icc (0:ℝ) 2
  rw [Units.val_inv_eq_inv_val]
  exact ⟨inv_nonneg.mpr (zero_le_one.trans (hr j).1.le),
    (inv_le_one_of_one_le₀ (hr j).1.le).trans (by norm_num)⟩

theorem mixed_haar_exists [Countable F] :
    ∃ (ν : ∀ w : P, Measure (fieldAt w)ˣ) (ρ : Measure ℝˣ) (μ : Measure Aˣ) (η : Measure A),
      (∀ w, (ν w).IsHaarMeasure) ∧ ρ.IsHaarMeasure ∧ μ.IsHaarMeasure ∧ η.IsAddHaarMeasure ∧
      (∀ w, ν w (Units.val ⁻¹' unitShell w) = 1) ∧
      ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2) ∧
      μ (mixedIdeleStd F) = (∏ _v : V, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)) ∧
      η (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹ := by
  choose ν hν hv using fun w : P => mixed_local_haar_exists w
  obtain ⟨_,_,_,η,hη,_,he,_⟩ := canonical_haar F
  letI := adelic_local F
  letI : T2Space A := by
    unfold AdeleRing InfiniteAdeleRing IsDedekindDomain.FiniteAdeleRing
    infer_instance
  letI : LocallyCompactSpace Aˣ := (mixed_units_closed (M := A)).locallyCompactSpace
  letI := mixed_real_units_haar
  let m : Measure Aˣ := Measure.haar
  haveI : m.IsHaarMeasure := by unfold m; infer_instance
  let c := ∏ _v : V, mixedRealUnitsMeasure (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)
  obtain ⟨hc,hf⟩ := mixed_window_bounds (F:=F) mixedRealUnitsMeasure
  obtain ⟨hp,hu⟩ := mixed_idele_box_bounds F m
  refine ⟨ν,mixedRealUnitsMeasure,(c * (m (mixedIdeleStd F))⁻¹) • m,η,hν,
    mixed_real_units_haar,Measure.IsHaarMeasure.smul m
      (mul_ne_zero hc (ENNReal.inv_ne_zero.mpr hu))
      (ENNReal.mul_ne_top hf (ENNReal.inv_ne_top.mpr hp)),hη,hv,mixed_real_unit_window_mass,?_,he⟩
  rw [Measure.smul_apply,smul_eq_mul,mul_assoc,ENNReal.inv_mul_cancel hp hu,mul_one]

end QuadraticTwists.Hilbert.Hecke
