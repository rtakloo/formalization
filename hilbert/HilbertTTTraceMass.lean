import HilbertTTTraceUnique
import HilbertTraceCovolume

/-!
# §26, TeX lines 5923–5946. Trace calibration of radial Poisson summation

Using the finite integral box normalization of lines 5405–5414,
derive both the additive Haar property and the fundamental mass of the
finite-times-real chart, with the order of factors used by WW-F523.
-/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory
open scoped Classical
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "Af" => FiniteAdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F
local notation "ι" => algebraMap F A
local notation "Ψ" => (mixedDomainChar (F:=F) mixedTraceChar)
attribute [local instance] adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
  ttAfMeas ttAfBorel
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

def ttTraceChart : (Af × (V → ℝ)) ≃ₜ+ A where
  toFun := ttRadialChart
  invFun x := (x.2,upperProj x)
  left_inv p := Prod.ext rfl (funext fun j => (archCoord j).apply_symm_apply _)
  right_inv x := Prod.ext (funext fun j => (archCoord j).symm_apply_apply _) rfl
  map_add' p q := Prod.ext (funext fun j => map_add (archCoord j).symm _ _) rfl
  continuous_toFun := by
    refine Continuous.prodMk (continuous_pi fun j => ?_) continuous_fst
    exact (InfinitePlace.Completion.isometryEquivRealOfIsReal
      (IsTotallyReal.isReal j)).symm.continuous.comp ((continuous_apply j).comp continuous_snd)
  continuous_invFun := continuous_snd.prodMk upper_proj_continuous

theorem tt_trace_chart_haar (ν : Measure Af) [SigmaFinite ν] [ν.IsAddHaarMeasure] :
    (ttRadialAdditive ν).IsAddHaarMeasure := by
  letI : MeasurableAdd Af :=
    ⟨fun _ => (continuous_const.add continuous_id).measurable,
      fun _ => (continuous_id.add continuous_const).measurable⟩
  change ((ν.prod volume).map (ttTraceChart (F:=F))).IsAddHaarMeasure
  infer_instance

theorem tt_trace_chart_box (ν : Measure Af) [SigmaFinite ν] :
    ttRadialAdditive ν (stdBox F) =
      ν (integralAdeles F) := by
  let D := Set.univ.pi (fun _ : V => Set.Ioo (0:ℝ) 1)
  let K := {x : Af | ∀ v, x v ∈ v.adicCompletionIntegers F}
  have he : (ttTraceChart (F:=F)) ⁻¹' stdBox F = K ×ˢ D := by
    ext p
    have hj (j : V) : archCoord j (((ttTraceChart (F:=F)) p).1 j) = p.2 j :=
      (archCoord j).apply_symm_apply _
    change ((∀ v, p.1 v ∈ v.adicCompletionIntegers F) ∧
      ∀ j, archCoord j (((ttTraceChart (F:=F)) p).1 j) ∈ Set.Ioo (0:ℝ) 1) ↔ p ∈ K ×ˢ D
    simp only [hj,Set.mem_prod,K,D,Set.mem_setOf_eq,Set.mem_pi,Set.mem_univ,forall_true_left]
  have hd : volume D = 1 := by
    rw [volume_pi,Measure.pi_pi]
    simp
  change (ν.prod volume).map (ttTraceChart (F:=F)).toHomeomorph (stdBox F) = ν K
  rw [(ttTraceChart (F:=F)).toHomeomorph.measurableEmbedding.map_apply]
  change (ν.prod volume) ((ttTraceChart (F:=F)) ⁻¹' stdBox F) = ν K
  rw [he,Measure.prod_prod,hd,mul_one]

local instance ttTraceFiniteLocal : LocallyCompactSpace Af :=
  (integral_compact F).locallyCompactSpace_of_mem_nhds_of_addGroup
    ((integral_open F).mem_nhds (show (0:Af) ∈ integralAdeles F from fun _ => zero_mem _))

variable [Countable F]
attribute [local instance] finite_sigma

/-- Construct the normalized finite additive measure rather than
requiring a preselected product measure on the full adèles. -/
theorem tt_trace_finite_exists (F : Type) [Field F] [NumberField F] [Countable F] :
    ∃ ν : Measure (FiniteAdeleRing (𝓞 F) F), ν.IsAddHaarMeasure ∧ SigmaFinite ν ∧
      ν (integralAdeles F) =
        ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹ := by
  let μ : Measure (FiniteAdeleRing (𝓞 F) F) := Measure.addHaar
  letI : μ.IsAddHaarMeasure := by unfold μ; infer_instance
  let K := integralAdeles F
  have he : K.Nonempty := ⟨0,fun _ => zero_mem _⟩
  have hp := ((integral_open F).measure_pos μ he).ne'
  have hf := ((integral_compact F).measure_lt_top (μ:=μ)).ne
  have hd : (0:ℝ) < Ideal.absNorm (differentIdeal ℤ (𝓞 F)) := by
    exact_mod_cast Nat.pos_of_ne_zero
      (mt Ideal.absNorm_eq_zero_iff.mp (trace_different_nonzero F))
  let v := ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹
  have hv : v ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  let c := v * (μ K)⁻¹
  have hc : c ≠ 0 := mul_ne_zero hv (ENNReal.inv_ne_zero.mpr hf)
  have ht : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hp)
  letI : (c • μ).IsAddHaarMeasure := Measure.IsAddHaarMeasure.smul μ hc ht
  refine ⟨c • μ,inferInstance,inferInstance,?_⟩
  change v * (μ K)⁻¹ * μ K = v
  rw [mul_assoc,ENNReal.inv_mul_cancel hp hf,mul_one]

theorem tt_trace_chart_mass (ν : Measure Af) [SigmaFinite ν] [ν.IsAddHaarMeasure]
    (cal : ν (integralAdeles F) =
      ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
    {s : Set A} (hs : IsAddFundamentalDomain F s (ttRadialAdditive ν)) :
    ((ttRadialAdditive ν).restrict s).real Set.univ = 1 := by
  letI := tt_trace_chart_haar ν
  exact volume_one_iff.mpr (trace_domain_mass_one _ ((tt_trace_chart_box ν).trans cal) hs)

theorem tt_trace_mass_poisson
    (ν : Measure Af) [ν.IsAddHaarMeasure]
    (cal : ν (integralAdeles F) =
      ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
    (sep : ∀ x : A, (∀ a : F, Ψ (ι a*x) = 1) → ∃ b : F, ι b = x)
    (h : V → ℕ) (hh : ∀ j, 2 ≤ h j)
    (ε : V → ℝ) (hε : ∀ j, |ε j| = 1) (f : Af → ℂ) (hf : Continuous f)
    (hfs : HasCompactSupport f)
    (hg : Continuous (ttRadialDual ν ttPeriodPhase f h))
    (hgs : HasCompactSupport (ttRadialDual ν ttPeriodPhase f h))
    (z : Aˣ) (scale : (ttRadialAdditive ν).map (fun x => x * (z⁻¹).val) =
      ENNReal.ofReal (mellinNorm z) • ttRadialAdditive ν) :
    (mellinNorm z : ℂ) * (∑' a : F, ttRadialTest true h ε
      (ttRadialDual ν ttPeriodPhase f h) (ι a * z.val)) =
        ∑' a : F, ttRadialTest false h ε f (ι a * (z⁻¹).val) := by
  letI := tt_trace_chart_haar ν
  have hs := trace_domain_fundamental (ttRadialAdditive ν)
  exact tt_trace_poisson ν hs (tt_trace_chart_mass ν cal hs) sep h hh ε hε f hf hfs hg hgs z scale

end QuadraticTwists.Hilbert.Hecke
