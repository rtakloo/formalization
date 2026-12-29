import HilbertTTWhittakerSummable
import HilbertWhittakerDescent

/-! §24, v1 lines 5416–5444. Transfer the zero constant term of a
cuspidal L² vector to pointwise vanishing for the continuous representative
on the two axes in the Whittaker expansion. The hypothesis is almost
everywhere on the full group. No restriction of a null set to either
axis is used, and the additive domains may be different. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open scoped Classical
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper hHaar adelicMeas adelicBorel fieldMeas addA
  axisAction axisConst axisMeas axisInv
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "ι" => algebraMap F A
local notation "U" => (AdeleRing (𝓞 F) F)ˣ
local notation "G" => TraceGroup F
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL F))

variable (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    {S : Set (AdeleRing (𝓞 F) F)} (hs : IsAddFundamentalDomain F S ξ)
    (vol : (ξ.restrict S).real Set.univ = 1)
    (φ : TraceQuotient F → ℂ) (hφ : Continuous φ)

def ttConstantTerm (S : Set A) (g : G) :=
  ∫ x in S, φ (q (axisUnipotent x * g)) ∂ξ

include hs vol hφ in
theorem tt_constant_continuous :
    Continuous (ttConstantTerm ξ φ S) ∧
    ∀ g : G, Integrable (fun x => φ (q (axisUnipotent x * g))) (ξ.restrict S) := by
  letI : T2Space A := by
    unfold AdeleRing InfiniteAdeleRing IsDedekindDomain.FiniteAdeleRing
    infer_instance
  letI : IsFiniteMeasure (ξ.restrict S) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,volume_one_iff.mp vol]
    exact ENNReal.one_lt_top⟩
  let f := fun g : G => fun x : A => φ (q (axisUnipotent x * g))
  have hu : Continuous (axisUnipotent (F:=F)) := axisFinite_cont.prodMk axisReal_cont
  have hf : Continuous (fun p : G × A => f p.1 p.2) :=
    hφ.comp ((leftProjection_cont _).comp ((hu.comp continuous_snd).mul continuous_fst))
  have hfix (g : G) : Continuous (f g) := hφ.comp ((leftProjection_cont _).comp (hu.mul (continuous_const (y:=g))))
  have he (a : F) (x y : A) : a +ᵥ (x+y) = (a +ᵥ x)+y := (add_assoc (ι a) x y).symm
  have hper (g : G) (a : F) (x : A) : f g (a +ᵥ x) = f g x :=
    congrArg φ (tt_fourier_period g a x)
  refine ⟨continuous_iff_continuousAt.mpr fun g => ?_,
    fun g => periodic_integrable hs vol he (hfix g) (hper g)⟩
  obtain ⟨J,hJ,hcover⟩ := periodic_cover hs vol he
  obtain ⟨K,hK,hg⟩ := exists_compact_mem_nhds g
  obtain ⟨C,hC⟩ := (hK.prod hJ).exists_bound_of_continuousOn hf.continuousOn
  refine continuousAt_of_dominated (μ:=ξ.restrict S) (x₀:=g) (F:=f) (bound:=fun _ => C)
    (Eventually.of_forall fun k => (hfix k).aestronglyMeasurable) ?_
    (integrable_const C) (Eventually.of_forall fun x =>
      (hφ.comp ((leftProjection_cont _).comp ((continuous_const (y:=axisUnipotent x)).mul continuous_id))).continuousAt)
  filter_upwards [hg] with k hk
  refine Eventually.of_forall fun x => ?_
  obtain ⟨a,ha⟩ := hcover x
  rw [← hper k a x]
  exact hC (k,a +ᵥ x) ⟨hk,ha⟩

variable (μ : Measure (FinitePGL F)) [μ.IsHaarMeasure]
  (η : InfinitePlace F → Measure RealPGL) [∀ v, (η v).IsHaarMeasure]
local notation "ν" => μ.prod (Measure.pi η)
variable (u : Lp ℂ 2 (traceVolume μ η)) (rep : ⇑u =ᵐ[traceVolume μ η] φ)

include rep hφ in
omit [ξ.Regular] in
theorem tt_constant_ae (T : Set A) :
    ttConstantTerm ξ (⇑u) T =ᵐ[ν] ttConstantTerm ξ φ T := by
  letI := trace_product_haar μ η
  letI := adelic_sigma F
  letI : SigmaFinite ξ := inferInstance
  let p := fun g : G => fun x : A =>
    u (q (axisUnipotent x*g)) = φ (q (axisUnipotent x*g))
  have hh : ∀ᵐ g ∂ν, u (q g) = φ (q g) :=
    leftProjection_ae (diagonalPGL F).range ν rep
  have hu : Continuous (axisUnipotent (F:=F)) := axisFinite_cont.prodMk axisReal_cont
  have hm : MeasurableSet {z : G × A | p z.1 z.2} := by
    have h : Measurable (fun z : G × A => q (axisUnipotent z.2*z.1)) :=
      (leftProjection_measurable _).comp ((hu.comp continuous_snd).mul continuous_fst).measurable
    exact measurableSet_eq_fun ((Lp.stronglyMeasurable u).measurable.comp h) (hφ.measurable.comp h)
  have hx : ∀ᵐ g ∂ν, ∀ᵐ x ∂ξ.restrict T, p g x := by
    refine (Measure.ae_ae_comm (μ:=ν) («ν»:=ξ.restrict T) (p:=p) hm).mpr (Eventually.of_forall fun x => ?_)
    exact (measurePreserving_mul_left ν (axisUnipotent x)).quasiMeasurePreserving.ae hh
  filter_upwards [hx] with g hg
  exact integral_congr_ae hg

include hs vol hφ rep in
theorem tt_constant_zero_iff {T : Set A} (ht : IsAddFundamentalDomain F T ξ) :
    (∀ᵐ g ∂ν, ttConstantTerm ξ (⇑u) T g = 0) ↔
      ∀ g : G, ttConstantTerm ξ φ S g = 0 := by
  letI := trace_product_haar μ η
  have he (g : G) : ttConstantTerm ξ φ T g = ttConstantTerm ξ φ S g := by
    refine ht.setIntegral_eq hs ?_
    exact fun a x => congrArg φ (tt_fourier_period g a x)
  have hp := tt_constant_ae ξ φ hφ μ η u rep T
  constructor
  · intro h
    have eq : ttConstantTerm ξ φ S =ᵐ[ν] (fun _ => 0) := by
      filter_upwards [hp,h] with g hg hz
      exact (he g).symm.trans (hg.symm.trans hz)
    exact congrFun (Measure.eq_of_ae_eq eq (tt_constant_continuous ξ hs vol φ hφ).1 continuous_const)
  intro h
  filter_upwards [hp] with g hg
  exact hg.trans ((he g).trans (h g))

include hs vol hφ rep in
theorem tt_cusp_axes {T : Set A} (ht : IsAddFundamentalDomain F T ξ)
    (cusp : ∀ᵐ g ∂ν, (∫ x in T, u (q (axisUnipotent x * g)) ∂ξ) = 0) :
    ∀ (j : Bool) (y : U), (∫ x in S, φ (q (axisUnipotent x * ttAxisTranslate j y)) ∂ξ) = 0 :=
  fun j y => (tt_constant_zero_iff ξ hs vol φ hφ μ η u rep ht).mp cusp (ttAxisTranslate j y)

end QuadraticTwists.Hilbert.Hecke
