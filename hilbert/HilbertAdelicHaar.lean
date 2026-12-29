import HilbertAdelicWindow
import HilbertWWTensor

/-! §§24–25. Project the actual adelic Haar measure on the cylinder
integral outside T. One normalization on A, independent of T, suffices. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory
open scoped Classical
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
attribute [local instance] localMeas localBorel localProper hHaar pairSigma pairInv
local instance adelicMeas : MeasurableSpace A := borel A
local instance adelicBorel : BorelSpace A := ⟨rfl⟩

theorem measurable_projection (T : Finset P) : Measurable (adeleProj T) := by
  have hf (v : HeightOneSpectrum (𝓞 F)) : Measurable (fun z : A => z.2 v) := by
    apply Continuous.measurable
    exact ((continuous_apply v).comp (RestrictedProduct.continuous_coe.comp
      (continuous_snd : Continuous (fun z : A => z.2))))
  have hr (j : V) : Measurable (fun z : A => archCoord j (z.1 j)) := by
    apply Continuous.measurable
    exact ((InfinitePlace.Completion.isometryEquivRealOfIsReal (IsTotallyReal.isReal j)).continuous.comp
      ((continuous_apply j).comp (continuous_fst : Continuous (fun z : A => z.1))))
  exact (measurable_pi_iff.mpr fun w : T => ((hf w.val.maximalIdeal).comp measurable_fst).prodMk
    ((hf w.val.maximalIdeal).comp measurable_snd)).prodMk
    (measurable_pi_iff.mpr fun j => ((hr j).comp measurable_fst).prodMk ((hr j).comp measurable_snd))

set_option maxHeartbeats 1500000 in
theorem adelic_factor (μ : Measure A) [μ.IsAddLeftInvariant] [SFinite μ]
    (hu : μ (stdBox F) = 1) (T : Finset P) :
    MeasurePreserving (adeleProj T)
      ((μ.prod μ).restrict ((cylinder T).prod (cylinder T))) (productHaar T) := by
  letI : MeasurableAdd A := by
    constructor
    · intro x; exact (continuous_const.add continuous_id).measurable
    · intro x; exact (continuous_id.add continuous_const).measurable
  letI : MeasurableAdd (A × A) :=
    ⟨fun x => ((measurable_const_add x.1).comp measurable_fst).prodMk
      ((measurable_const_add x.2).comp measurable_snd),
     fun x => ((measurable_add_const x.1).comp measurable_fst).prodMk
      ((measurable_add_const x.2).comp measurable_snd)⟩
  letI : ∀ w : T, (pairHaar w.val).IsAddLeftInvariant := fun _ => by infer_instance
  letI : ∀ w : T, SigmaFinite (pairHaar w.val) := fun _ => by infer_instance
  letI : (Measure.pi (fun w : T => pairHaar w.val)).IsAddLeftInvariant :=
    Measure.pi.isAddLeftInvariant _
  letI : (volume : Measure (V → ℝ × ℝ)).IsAddLeftInvariant := by
    rw [volume_pi]; exact Measure.pi.isAddLeftInvariant _
  letI : (productHaar T).IsAddLeftInvariant := by
    unfold productHaar
    apply Measure.prod.instIsAddLeftInvariant
  letI : SigmaFinite (productHaar T) := by unfold productHaar; infer_instance
  have hz : productHaar T (projBox T) ≠ 0 := by rw [box_volume]; exact one_ne_zero
  have hn : (projBox T).Nonempty := Set.nonempty_iff_ne_empty.mpr (fun h =>
    hz (h ▸ measure_empty))
  refine haar_projection _ _ _ _ (measurable_projection T) (adele_lift T)
    (projBox T) (box_open T) hn hz ?_ ?_
  · rw [box_volume]; exact ENNReal.one_ne_top
  rw [box_preimage,Measure.prod_prod,hu,one_mul,box_volume]

end QuadraticTwists.Hilbert.Hecke
