import HilbertAdeleCompact

/-! Existence of a single invariant adelic measure inducing the product
on every cylinder, in the unit-volume convention at the finite places. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory
open scoped Classical ENNReal
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "Af" => FiniteAdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
attribute [local instance] adelicMeas adelicBorel localMeas localBorel localProper hHaar pairSigma pairInv

omit [IsTotallyReal F] in
theorem adelic_local : LocallyCompactSpace A := by
  haveI : LocallyCompactSpace Af :=
    (integral_compact F).locallyCompactSpace_of_mem_nhds_of_addGroup
      ((integral_open F).mem_nhds (show (0:Af) ∈ integralAdeles F from fun _ => zero_mem _))
  unfold AdeleRing
  infer_instance

theorem adelic_sigma [Countable F] : SigmaCompactSpace A := by
  letI := finite_sigma F
  haveI : SigmaCompactSpace (InfiniteAdeleRing F) := by
    haveI : ∀ j : V, SigmaCompactSpace j.Completion := by
      intro j
      let e := (InfinitePlace.Completion.isometryEquivRealOfIsReal (IsTotallyReal.isReal j)).symm
      exact ⟨e.surjective.range_eq ▸ isSigmaCompact_range e.continuous⟩
    unfold InfiniteAdeleRing
    infer_instance
  unfold AdeleRing
  infer_instance

theorem box_positive (μ : Measure A) [μ.IsAddHaarMeasure] :
    μ (stdBox F) ≠ 0 ∧ μ (stdBox F) ≠ ∞ := by
  let arch := fun y : V → ℝ => (fun j => (archCoord j).symm (y j) : InfiniteAdeleRing F)
  have hc : Continuous arch := continuous_pi fun j =>
    (InfinitePlace.Completion.isometryEquivRealOfIsReal (IsTotallyReal.isReal j)).symm.continuous.comp
      (continuous_apply j)
  have ho : IsOpen (stdBox F) := by
    have hr : IsOpen {x : InfiniteAdeleRing F | ∀ j, archCoord j (x j) ∈ Set.Ioo (0:ℝ) 1} := by
      simp only [Set.setOf_forall]
      exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage
        ((InfinitePlace.Completion.isometryEquivRealOfIsReal (IsTotallyReal.isReal j)).continuous.comp
          (continuous_apply j))
    exact ((integral_open F).preimage continuous_snd).inter (hr.preimage continuous_fst)
  have hn : (stdBox F).Nonempty := by
    refine ⟨(arch (fun _ => 1/2),0),fun _ => zero_mem _,?_⟩
    intro j
    change archCoord j ((archCoord j).symm (1/2)) ∈ Set.Ioo (0:ℝ) 1
    rw [RingEquiv.apply_symm_apply]
    constructor <;> norm_num
  refine ⟨(ho.measure_pos μ hn).ne',?_⟩
  have hl := (isCompact_univ_pi (fun _ : V => isCompact_Icc (a := (0:ℝ)) (b := 1))).image hc
  refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_) ((hl.prod (integral_compact F)).measure_lt_top))
  rintro x ⟨hf,hr⟩
  refine ⟨⟨fun j => archCoord j (x.1 j),fun j _ => Set.Ioo_subset_Icc_self (hr j),?_⟩,hf⟩
  exact funext fun j => (archCoord j).symm_apply_apply _

set_option maxHeartbeats 1200000 in
theorem exists_adelic_haar [Countable F] :
    ∃ μ : Measure A, μ.IsAddHaarMeasure ∧ SigmaFinite μ ∧ μ (stdBox F) = 1 ∧
      ∀ T : Finset P, MeasurePreserving (adeleProj T)
        ((μ.prod μ).restrict ((cylinder T).prod (cylinder T))) (productHaar T) := by
  letI := adelic_local F
  letI := adelic_sigma F
  let μ : Measure A := Measure.addHaar
  haveI : μ.IsAddHaarMeasure := by unfold μ; infer_instance
  obtain ⟨hp,hf⟩ := box_positive F μ
  let c := (μ (stdBox F))⁻¹
  haveI : NeZero c := ⟨ENNReal.inv_ne_zero.mpr hf⟩
  haveI : Fact (c ≠ ∞) := ⟨ENNReal.inv_ne_top.mpr hp⟩
  let ν := c • μ
  haveI : ν.IsAddHaarMeasure := Measure.IsAddHaarMeasure.smul μ (ENNReal.inv_ne_zero.mpr hf) (ENNReal.inv_ne_top.mpr hp)
  have hν : ν (stdBox F) = 1 := ENNReal.inv_mul_cancel hp hf
  exact ⟨ν,inferInstance,inferInstance,hν,adelic_factor ν hν⟩

end QuadraticTwists.Hilbert.Hecke
