import HilbertTraceOrthogonality
import HilbertDifferentDiscriminant
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-! §§24–25. Lift the integer lattice parallelepiped to the integral
finite cylinder. Principal parts give the finite reduction and the
mixed embedding discriminant formula evaluates the real volume. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain HeightOneSpectrum WithZeroMulInt MeasureTheory Finset
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "A" => AdeleRing (𝓞 F) F
local notation "ι" => algebraMap F A
local notation "C" => (cylinder (F:=F) ∅)
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv

theorem trace_finite_reduce (x : A) : ∃ a : F, ι a + x ∈ C := by
  let T := (integral_cofinite (x,x)).toFinset
  let a := fun w : P => mixedPart w (x.2 w.maximalIdeal)
  have hsum (v : P) (B : Finset P) (hv : v ∉ B) :
      finiteEmbedding v (∑ w ∈ B, a w) ∈ v.maximalIdeal.adicCompletionIntegers F := by
    rw [map_sum]
    refine sum_mem fun w hw => (completion_le v.maximalIdeal _).mp ?_
    change ‖FinitePlace.embedding v.maximalIdeal (a w)‖ ≤ 1
    rw [FinitePlace.norm_embedding_eq]
    exact (mixed_principal_part w _).choose_spec.2 v (fun e => hv (e.symm ▸ hw))
  have he (v : P) : x.2 v.maximalIdeal - finiteEmbedding v (∑ w ∈ T, a w) ∈
      v.maximalIdeal.adicCompletionIntegers F := by
    by_cases hv : v ∈ T
    · rw [← add_sum_erase T a hv,map_add,← sub_sub]
      exact sub_mem ((completion_le v.maximalIdeal _).mp
        (mixed_principal_part v (x.2 v.maximalIdeal)).choose_spec.1) (hsum v _ (by simp))
    refine sub_mem ?_ (hsum v _ hv)
    exact Classical.byContradiction fun h => hv
      ((integral_cofinite (x,x)).mem_toFinset.mpr (fun hh => h hh.1))
  refine ⟨-(∑ w ∈ T, a w),?_⟩
  rw [map_neg,neg_add_eq_sub]
  intro v _
  have h := he (FinitePlace.mk v)
  change x.2 (FinitePlace.mk v).maximalIdeal -
    FinitePlace.embedding (FinitePlace.mk v).maximalIdeal (∑ w ∈ T, a w) ∈ _ at h
  rw [FinitePlace.maximalIdeal_mk] at h
  exact h

theorem trace_finite_integer (a : F) : ι a ∈ C ↔ ∃ b : 𝓞 F, (b:F) = a := by
  constructor
  · intro ha
    apply mem_integers_of_valuation_le_one F (R:=𝓞 F)
    intro v
    have h : ‖FinitePlace.embedding v a‖ ≤ 1 := (completion_le v _).mpr (ha v (by simp))
    rw [FinitePlace.norm_def',NNReal.coe_le_one,toNNReal_le_one_iff (one_lt_absNorm_nnreal v)] at h
    exact h
  rintro ⟨b,rfl⟩ v _
  exact (completion_le v _).mp (FinitePlace.norm_le_one v b)

variable [IsTotallyReal F]
local notation "M" => mixedEmbedding.mixedSpace F
local notation "B" => mixedEmbedding.latticeBasis F
local notation "W" => ZSpan.fundamentalDomain B

def traceProjection : A →+ M where
  toFun x := (fun j => upperProj x j.val,0)
  map_zero' := by simp; rfl
  map_add' := by intros; simp; rfl

theorem trace_projection_cont : Continuous (traceProjection (F:=F)) :=
  Continuous.prodMk (continuous_pi fun j => (continuous_apply j.val).comp upper_proj_continuous)
    continuous_const

theorem trace_projection_diag (x : F) :
    traceProjection (ι x) = mixedEmbedding F x := by
  haveI : IsEmpty {j : InfinitePlace F // j.IsComplex} :=
    Fintype.card_eq_zero_iff.mp (IsTotallyReal.nrComplexPlaces_eq_zero F)
  refine Prod.ext (funext fun j => ?_) (Subsingleton.elim _ _)
  exact InfinitePlace.Completion.extensionEmbedding_of_isReal_coe j.property x

theorem trace_domain_fundamental (μ : Measure A) :
    IsAddFundamentalDomain F (traceProjection ⁻¹' W ∩ C) μ := by
  have hm := (ZSpan.fundamentalDomain_measurableSet B).preimage trace_projection_cont.measurable
  refine IsAddFundamentalDomain.mk' (hm.inter (cylinder_open ∅).measurableSet).nullMeasurableSet ?_
  intro x
  obtain ⟨a,ha⟩ := trace_finite_reduce x
  let y := ι a + x
  obtain ⟨⟨z,hz⟩,he,hu⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain B (traceProjection y)
  obtain ⟨b,hb⟩ := (mixedEmbedding.mem_span_latticeBasis F).mp hz
  change mixedEmbedding F (b:F) = z at hb
  have h (c : F) : ι (c+a) + x = ι c + y := by rw [map_add,add_assoc]
  refine ⟨(b:F)+a,?_,?_⟩
  · change ι ((b:F)+a) + x ∈ _
    rw [h]
    refine ⟨?_,(C).add_mem ((trace_finite_integer _).mpr ⟨b,rfl⟩) ha⟩
    rw [Set.mem_preimage,map_add,trace_projection_diag,hb]
    exact he
  intro c hc
  change ι c + x ∈ _ at hc
  have hc' : ι (c-a) + y = ι c + x := by rw [← h,sub_add_cancel]
  rw [← hc'] at hc
  have hi := ((C).add_mem_cancel_right ha).mp hc.2
  obtain ⟨u,hu'⟩ := (trace_finite_integer _).mp hi
  have hz' : mixedEmbedding F (c-a) ∈ Submodule.span ℤ (Set.range B) :=
    (mixedEmbedding.mem_span_latticeBasis F).mpr ⟨u,congrArg (mixedEmbedding F) hu'⟩
  have hh := hc.1
  rw [Set.mem_preimage,map_add,trace_projection_diag] at hh
  have eq : mixedEmbedding F (c-a) = z := congrArg Subtype.val (hu ⟨_,hz'⟩ hh)
  exact sub_eq_iff_eq_add.mp ((mixedEmbedding F).injective (eq.trans hb.symm))

theorem trace_projection_measure (μ : Measure A) [μ.IsAddHaarMeasure] :
    MeasurePreserving traceProjection (μ.restrict C) (μ (stdBox F) • volume) := by
  haveI : IsEmpty {j : InfinitePlace F // j.IsComplex} :=
    Fintype.card_eq_zero_iff.mp (IsTotallyReal.nrComplexPlaces_eq_zero F)
  let D : Set M := Set.univ.pi (fun _ => Set.Ioo (0:ℝ) 1) ×ˢ Set.univ
  have ho : IsOpen D := (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).prod isOpen_univ
  have hn : D.Nonempty :=
    ⟨(fun _ => 1/2,0),fun _ _ => by constructor <;> norm_num,Set.mem_univ _⟩
  have hd : volume D = 1 := by
    unfold D
    rw [Measure.volume_eq_prod, Measure.prod_prod,volume_pi,Measure.pi_pi,volume_pi,Measure.pi_univ]
    simp
  have hl (y : M) : ∃ x ∈ C, traceProjection x = y := by
    refine ⟨((fun j => (archCoord j).symm (y.1 ⟨j,IsTotallyReal.isReal j⟩)),0),
      fun _ _ => zero_mem _,Prod.ext (funext fun j => ?_) (Subsingleton.elim _ _)⟩
    exact (archCoord j.val).apply_symm_apply _
  have he : traceProjection ⁻¹' D ∩ C = stdBox F := by
    ext x
    constructor
    · intro h
      exact ⟨fun v => h.2 v (by simp),fun j => h.1.1 ⟨j,IsTotallyReal.isReal j⟩ (Set.mem_univ _)⟩
    intro h
    exact ⟨⟨fun j _ => h.2 j.val,Set.mem_univ _⟩,fun v _ => h.1 v⟩
  obtain ⟨hp,hf⟩ := box_positive F μ
  letI : SigmaFinite (μ (stdBox F) • volume : Measure M) := by
    rw [← ENNReal.coe_toNNReal hf]
    change SigmaFinite ((μ (stdBox F)).toNNReal • volume : Measure M)
    infer_instance
  have hm : (μ (stdBox F) • volume : Measure M) D = μ (stdBox F) := by
    rw [Measure.smul_apply,smul_eq_mul,hd,mul_one]
  exact haar_projection μ _ _ _ trace_projection_cont.measurable hl D ho hn
    (by rw [hm]; exact hp) (by rw [hm]; exact hf) (by rw [he,hm])

theorem trace_domain_mass [Countable F] (μ : Measure A) [μ.IsAddHaarMeasure]
    {s : Set A} (hs : IsAddFundamentalDomain F s μ) :
    μ s = μ (stdBox F) * ENNReal.ofReal (Real.sqrt |(discr F:ℝ)|) := by
  have hw := ZSpan.fundamentalDomain_measurableSet B
  have he := (trace_projection_measure μ).measure_preimage hw.nullMeasurableSet
  rw [Measure.restrict_apply (trace_projection_cont.measurable hw),Measure.smul_apply,
    smul_eq_mul,mixedEmbedding.volume_fundamentalDomain_latticeBasis F,
    IsTotallyReal.nrComplexPlaces_eq_zero F,pow_zero,one_mul] at he
  rw [hs.measure_eq (trace_domain_fundamental μ),he]
  congr 1
  rw [← ENNReal.ofReal_coe_nnreal,Real.coe_sqrt,coe_nnnorm,Int.norm_eq_abs]

theorem trace_domain_mass_one [Countable F] (μ : Measure A) [μ.IsAddHaarMeasure]
    (hm : μ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
    {s : Set A} (hs : IsAddFundamentalDomain F s μ) : μ s = 1 := by
  have hn : (discr F : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero F
  have hp := Real.sqrt_pos.2 (abs_pos.mpr hn)
  rw [trace_domain_mass μ hs,hm,different_norm_discriminant F,
    Nat.cast_natAbs,Int.cast_abs,ENNReal.ofReal_inv_of_pos hp]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

end QuadraticTwists.Hilbert.Hecke
