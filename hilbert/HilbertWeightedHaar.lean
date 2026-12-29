import HilbertGlobalHaar

/-! The normalization at the different. Put c_v = q_v^(-d_v/2) at
the exceptional places and one elsewhere. The plane picks up the
square of their product. No change of variables in the test is made. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
attribute [local instance] adelicMeas adelicBorel localMeas localBorel localProper hHaar pairSigma pairInv

def scaledPlane (c : P → ℝ≥0∞) (w : P) : Measure (pairAt w) :=
  (c w * c w) • pairHaar w

def weightedHaar (c : P → ℝ≥0∞) (T : Finset P) :
    Measure ((∀ w : T, pairAt w.val) × (V → ℝ × ℝ)) :=
  (Measure.pi (fun w : T => scaledPlane c w.val)).prod volume

omit [IsTotallyReal F] in
theorem scaled_sigma (c : P → ℝ≥0∞) (hf : ∀ w, c w ≠ ∞) (w : P) :
    SigmaFinite (scaledPlane c w) := by
  unfold scaledPlane
  rw [← ENNReal.coe_toNNReal (ENNReal.mul_ne_top (hf w) (hf w))]
  change SigmaFinite ((c w * c w).toNNReal • pairHaar w)
  infer_instance

omit [IsTotallyReal F] in
theorem weighted_volume (c : P → ℝ≥0∞) (E T : Finset P) (he : E ⊆ T)
    (hu : ∀ w ∉ E, c w = 1) (hf : ∀ w, c w ≠ ∞) :
    weightedHaar c T (projBox T) = (∏ w ∈ E, c w) * (∏ w ∈ E, c w) := by
  have hi (w : P) : scaledPlane c w (intPair w) = c w * c w := by
    unfold scaledPlane pairHaar intPair
    rw [Measure.smul_apply,smul_eq_mul,Measure.prod_prod,unit_mass,one_mul,mul_one]
  letI : ∀ w : T, SigmaFinite (scaledPlane c w.val) := fun w => scaled_sigma c hf w.val
  unfold weightedHaar projBox
  rw [Measure.prod_prod,Measure.pi_pi,volume_pi,Measure.pi_pi]
  simp only [hi,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,sub_zero,
    ENNReal.ofReal_one,one_mul,prod_const_one,mul_one,prod_mul_distrib]
  rw [prod_coe_sort T c,prod_subset he (fun w _ hw => hu w hw)]

set_option maxHeartbeats 1600000 in
theorem weighted_factor (μ : Measure A) [μ.IsAddLeftInvariant] [SFinite μ]
    (c : P → ℝ≥0∞) (E T : Finset P) (he : E ⊆ T)
    (hu : ∀ w ∉ E, c w = 1) (hf : ∀ w, c w ≠ ∞) (hp : ∀ w, c w ≠ 0)
    (hm : μ (stdBox F) = ∏ w ∈ E, c w) :
    MeasurePreserving (adeleProj T)
      ((μ.prod μ).restrict ((cylinder T).prod (cylinder T))) (weightedHaar c T) := by
  letI : MeasurableAdd A := by
    constructor
    · intro x; exact (continuous_const.add continuous_id).measurable
    · intro x; exact (continuous_id.add continuous_const).measurable
  letI : MeasurableAdd (A × A) :=
    ⟨fun x => ((measurable_const_add x.1).comp measurable_fst).prodMk
      ((measurable_const_add x.2).comp measurable_snd),
     fun x => ((measurable_add_const x.1).comp measurable_fst).prodMk
      ((measurable_add_const x.2).comp measurable_snd)⟩
  letI : ∀ w : T, (scaledPlane c w.val).IsAddLeftInvariant := fun w => by
    unfold scaledPlane; infer_instance
  letI : ∀ w : T, SigmaFinite (scaledPlane c w.val) := fun w => scaled_sigma c hf w.val
  letI : (Measure.pi (fun w : T => scaledPlane c w.val)).IsAddLeftInvariant :=
    Measure.pi.isAddLeftInvariant _
  letI : (volume : Measure (V → ℝ × ℝ)).IsAddLeftInvariant := by
    rw [volume_pi]; exact Measure.pi.isAddLeftInvariant _
  letI : (weightedHaar c T).IsAddLeftInvariant := by
    unfold weightedHaar
    apply Measure.prod.instIsAddLeftInvariant
  letI : SigmaFinite (weightedHaar c T) := by unfold weightedHaar; infer_instance
  have hw := weighted_volume c E T he hu hf
  have hz : weightedHaar c T (projBox T) ≠ 0 := by
    rw [hw]
    have h := prod_ne_zero_iff.mpr (fun w (_ : w ∈ E) => hp w)
    exact mul_ne_zero h h
  have hn : (projBox T).Nonempty := Set.nonempty_iff_ne_empty.mpr (fun h =>
    hz (h ▸ measure_empty))
  refine haar_projection _ _ _ _ (measurable_projection T) (adele_lift T)
    (projBox T) (box_open T) hn hz ?_ ?_
  · rw [hw]
    have ht := ENNReal.prod_ne_top (s := E) (f := c) (fun w _ => hf w)
    exact ENNReal.mul_ne_top ht ht
  rw [box_preimage,Measure.prod_prod,hm,hw]

theorem exists_weighted [Countable F] (c : P → ℝ≥0∞) (E : Finset P)
    (hu : ∀ w ∉ E, c w = 1) (hf : ∀ w, c w ≠ ∞) (hp : ∀ w, c w ≠ 0) :
    ∃ μ : Measure A, μ.IsAddHaarMeasure ∧ SigmaFinite μ ∧ μ (stdBox F) = ∏ w ∈ E, c w ∧
      ∀ T : Finset P, E ⊆ T → MeasurePreserving (adeleProj T)
        ((μ.prod μ).restrict ((cylinder T).prod (cylinder T))) (weightedHaar c T) := by
  obtain ⟨ν,hν,hs,hb,_⟩ := exists_adelic_haar F
  letI := hν
  letI := adelic_sigma F
  letI := adelic_local F
  let C := ∏ w ∈ E, c w
  let μ := C • ν
  haveI : μ.IsAddHaarMeasure := Measure.IsAddHaarMeasure.smul ν
    (prod_ne_zero_iff.mpr (fun w _ => hp w)) (ENNReal.prod_ne_top (fun w _ => hf w))
  have hm : μ (stdBox F) = C := by
    unfold μ
    rw [Measure.smul_apply,smul_eq_mul,hb,mul_one]
  exact ⟨μ,inferInstance,inferInstance,hm,fun T he => weighted_factor μ c E T he hu hf hp hm⟩

end QuadraticTwists.Hilbert.Hecke
