import HilbertTTRadialDilation
import HilbertTTTraceSeparate
import HilbertWhittakerAxis

/-! §24, v1 lines 5416–5449. Recover the unipotent Fourier expansion
used for the common period coefficient in the calculation attributed
to Wei, Yang and Zhao §3.1. Absolute summability is required only at
the specified group element. The trace mode convention is positive,
whereas the Whittaker integral uses the conjugate character. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "ι" => algebraMap F A
local notation "ψ" => (mixedDomainChar (F:=F) mixedTraceChar)
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL F))
local notation "r" => Units.map (RingHom.toMonoidHom ι)
local notation "G" => Additive Fˣ
attribute [local instance] adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
  localMeas localBorel localProper hHaar finiteGroupTop

theorem tt_fourier_local {K : Type} [Field K] (a : Kˣ) (x : K) :
    localClass (axisUnit (a.val*x)) * localClass (mellinUnit a) =
    localClass (mellinUnit a) * localClass (axisUnit x) := by
  rw [← map_mul,← map_mul]
  apply congrArg localClass
  apply Units.ext
  change (!![1,a.val*x;0,1] : LocalMat K) * !![a.val,0;0,1] =
    !![a.val,0;0,1] * !![1,x;0,1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

theorem tt_fourier_conjugate (a : Aˣ) (x : A) :
    axisUnipotent (a.val*x) * mellinRepresentative a =
      mellinRepresentative a * axisUnipotent x := by
  apply Prod.ext
  · apply Subtype.ext
    funext w
    change localClass (axisUnit (finiteAxisCoord w (a.val*x))) *
      localClass (mellinUnit (mellinFiniteUnit w a)) =
      localClass (mellinUnit (mellinFiniteUnit w a)) * localClass (axisUnit (finiteAxisCoord w x))
    rw [map_mul]
    exact tt_fourier_local (mellinFiniteUnit w a) _
  funext v
  change localClass (axisUnit (realAxisCoord v (a.val*x))) *
    localClass (mellinUnit (mellinRealUnit v a)) =
    localClass (mellinUnit (mellinRealUnit v a)) * localClass (axisUnit (realAxisCoord v x))
  rw [map_mul]
  exact tt_fourier_local (mellinRealUnit v a) _

theorem tt_fourier_period (g : TraceGroup F) (a : F) (x : A) :
    q (axisUnipotent (ι a+x) * g) = q (axisUnipotent x * g) := by
  have he : axisUnipotent (ι a+x) =
      diagonalPGL F (localClass (axisUnit a)) * axisUnipotent x :=
    Prod.ext (axisFinite_add a x) (axisReal_add a x)
  rw [he,mul_assoc]
  exact leftProjection_smul (diagonalPGL F).range
    ⟨_,⟨localClass (axisUnit a),rfl⟩⟩ _

variable [Countable F] (μ : Measure (AdeleRing (𝓞 F) F)) [μ.IsAddHaarMeasure]
  (s : Set (AdeleRing (𝓞 F) F)) (hs : IsAddFundamentalDomain F s μ)
  (φ : TraceQuotient F → ℂ)

include hs in
theorem tt_fourier_whittaker (g : TraceGroup F) (a : Fˣ) :
    whittakerAxis ψ μ s φ (mellinRepresentative (r a) * g) =
      ∫ x in s, conj (ψ (ι (a:F)*x)) * φ (q (axisUnipotent x * g)) ∂μ := by
  let e : A ≃ᵐ A := {
    toFun := fun x => (r a).val*x
    invFun := fun x => ((r a)⁻¹).val*x
    left_inv := fun x => by dsimp only; rw [← mul_assoc,Units.inv_mul,one_mul]
    right_inv := fun x => by dsimp only; rw [← mul_assoc,Units.mul_inv,one_mul]
    measurable_toFun := (continuous_const.mul continuous_id).measurable
    measurable_invFun := (continuous_const.mul continuous_id).measurable }
  have hp : MeasurePreserving e μ μ := by
    refine ⟨e.measurable,?_⟩
    have h := tt_adelic_dilation (r a⁻¹) μ
    rw [mellinNorm_rational,ENNReal.ofReal_one,one_smul,map_inv,inv_inv] at h
    rw [show (e : A → A) = fun x => x*(r a).val from funext fun x => mul_comm _ _]
    exact h
  let d : F ≃ F := Equiv.mulLeft₀ (a⁻¹).val (a⁻¹).ne_zero
  have ht : IsAddFundamentalDomain F (e ⁻¹' s) μ := by
    refine hs.preimage_of_equiv hp.quasiMeasurePreserving d.bijective (fun b x => ?_)
    change ι (a:F) * (ι ((a⁻¹).val*b)+x) = ι b + ι (a:F)*x
    rw [mul_add,← map_mul,← mul_assoc,Units.mul_inv,one_mul]
  let H := fun x : A => conj (ψ (ι (a:F)*x)) * φ (q (axisUnipotent x*g))
  have hi : (∫ x in e ⁻¹' s, H x ∂μ) = ∫ x in s, H x ∂μ := by
    refine ht.setIntegral_eq hs (fun b x => ?_)
    change H (ι b+x) = H x
    unfold H
    rw [tt_fourier_period,add_comm (ι b),trace_frequency_period]
  refine Eq.trans ?_ hi
  unfold whittakerAxis
  rw [← hp.setIntegral_preimage_emb e.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change conj (ψ ((r a).val*x)) * φ (q (axisUnipotent ((r a).val*x) *
    (mellinRepresentative (r a)*g))) = H x
  rw [← mul_assoc,tt_fourier_conjugate,mul_assoc,mellinRepresentative_rational]
  have he := leftProjection_smul (diagonalPGL F).range
    ⟨_,⟨localClass (mellinUnit a),rfl⟩⟩ (axisUnipotent x*g)
  exact congrArg (fun z => conj (ψ (ι (a:F)*x)) * φ z) he


include hs in
theorem tt_fourier_at [μ.Regular] (vol : (μ.restrict s).real Set.univ = 1)
    (hφ : Continuous φ) (g : TraceGroup F)
    (cusp : (∫ x in s, φ (q (axisUnipotent x*g)) ∂μ) = 0)
    (absum : Summable (fun b : G => whittakerAxis ψ μ s φ
      (mellinRepresentative (r b.toMul) * g))) :
    φ (q g) = ∑' b : G, whittakerAxis ψ μ s φ (mellinRepresentative (r b.toMul) * g) := by
  letI : IsFiniteMeasure (μ.restrict s) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,volume_one_iff.mp vol]
    exact ENNReal.one_lt_top⟩
  let P := fun x : A => φ (q (axisUnipotent x*g))
  have hP : Continuous P := hφ.comp ((leftProjection_cont _).comp
    ((axisFinite_cont.prodMk axisReal_cont).mul continuous_const))
  have hper (a : F) (x : A) : P (ι a+x) = P x := congrArg φ (tt_fourier_period g a x)
  let c := fun a : F => ∫ x in s, ψ (ι a*x) * P x ∂μ
  have h0 : ψ 0 = 1 := by simpa using mixed_trace_diagonal (0:F)
  have hc₀ : c 0 = 0 := by simpa [c,h0,P] using cusp
  have he (a : Fˣ) : c (-(a:F)) = whittakerAxis ψ μ s φ (mellinRepresentative (r a) * g) := by
    rw [tt_fourier_whittaker μ s hs φ]
    apply integral_congr_ae
    filter_upwards with x
    have ht := (mixed_global_trace (Classical.arbitrary (InfinitePlace F))).2.2.2.2 0 (ι (a:F)*x)
    rw [zero_sub,h0,one_mul] at ht
    rw [map_neg,neg_mul,ht]
    rfl
  let p := fun a : F => c (-a)
  let e : G ≃ {x : F // x ≠ 0} := Additive.toMul.trans unitsEquivNeZero
  have hv : Summable (fun x : {x : F // x ≠ 0} => p x.val) :=
    e.summable_iff.mp (absum.congr fun b => (he b.toMul).symm)
  have hi : {x : F | x ≠ 0}.indicator p = p := by
    funext x
    by_cases hx : x = 0 <;> simp [Set.indicator,hx,p,hc₀]
  have hp : Summable p := hi ▸ (summable_subtype_iff_indicator (s:={x : F | x ≠ 0}) (f:=p)).mp hv
  have hc : Summable c := (Equiv.neg F).summable_iff.mp hp
  obtain ⟨hQ,hq,hQ0,hcoeff⟩ := tt_period_synthesis hs vol c hc
  have h := tt_trace_unique hs vol (fun x => (tt_trace_separate x).mp)
    _ _ hP hQ hper hq (fun a => (hcoeff a).symm)
  have hv0 := (congrFun h 0).trans hQ0
  rw [show P 0 = φ (q g) by simp [P,axisUnipotent_zero]] at hv0
  refine hv0.trans (((Equiv.neg F).tsum_eq c).symm.trans ?_)
  change (∑' a, p a) = _
  refine Eq.trans ?_ (tsum_congr (fun b : G => he b.toMul))
  refine Eq.trans ?_ (e.tsum_eq (fun x => p x.val)).symm
  refine Eq.trans ?_ (_root_.tsum_subtype {x : F | x ≠ 0} p).symm
  rw [hi]

end QuadraticTwists.Hilbert.Hecke
