import HilbertMixedSelfDual
import HilbertDomainTranslations

/-! §§24–25, v1 lines 5405–5414 and 5669–5678. The trace characters
descend continuously to the additive quotient. Translation inside an
arbitrary fundamental domain proves their orthogonality. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open scoped Classical
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "ι" => algebraMap F A
local notation "ψ" => (mixedDomainChar (F:=F) mixedTraceChar)
local notation "H" => AddMonoidHom.range (RingHom.toAddMonoidHom ι)
attribute [local instance] adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem trace_character_continuous : Continuous ψ := by
  have ha := (mixed_global_trace (Classical.arbitrary (InfinitePlace F))).1
  let g := fun x : A => ∏ j : InfinitePlace F, charOne (upperProj x j)
  have hg : Continuous g := by
    apply continuous_finset_prod
    intro j _
    have h : Continuous (fun x : A => upperProj x j) := (continuous_apply j).comp upper_proj_continuous
    unfold charOne
    fun_prop
  rw [continuous_iff_continuousAt]
  intro x
  apply ((hg.comp (continuous_id.sub (continuous_const (y:=x)))).mul
    (continuous_const (y:=ψ x))).continuousAt.congr_of_eventuallyEq
  have h0 : ∀ᶠ y : A in 𝓝 x, y-x ∈ (cylinder ∅ : AddSubgroup A) :=
    ((continuous_id.sub (continuous_const (y:=x))).continuousAt).eventually
      ((cylinder_open (F:=F) ∅).mem_nhds (by simpa using (cylinder ∅ : AddSubgroup A).zero_mem))
  filter_upwards [h0] with y hy
  have he : ψ (y-x) = g (y-x) := by
    rw [mixedDomainChar,finprod_eq_one_of_forall_eq_one (fun w =>
      mixed_trace_char_one w _ ((completion_le _ _).mpr (hy w.maximalIdeal (by simp)))),one_mul]
    rfl
  change ψ y = g (y-x) * ψ x
  rw [← he,← ha,sub_add_cancel]

theorem trace_frequency_period (a b : F) (x : A) :
    ψ (ι a * (x + ι b)) = ψ (ι a * x) := by
  have ha := (mixed_global_trace (Classical.arbitrary (InfinitePlace F))).1
  rw [mul_add,← map_mul,ha,mixed_trace_diagonal,mul_one]

theorem trace_frequency_quotient (a : F) :
    ∃ f : (A ⧸ H) → ℂ, Continuous f ∧ ∀ x : A, f x = ψ (ι a * x) := by
  let f : (A ⧸ H) → ℂ := Quotient.lift (fun x : A => ψ (ι a*x)) (by
    intro x y h
    have e : (x : A ⧸ H) = y := Quotient.sound h
    obtain ⟨b,hb⟩ := QuotientAddGroup.eq_iff_sub_mem.mp e
    change ι b = x-y at hb
    have hx : y + ι b = x := by rw [hb,add_sub_cancel]
    exact (congrArg (fun z => ψ (ι a*z)) hx.symm).trans (trace_frequency_period a b y))
  refine ⟨f,(QuotientAddGroup.isQuotientMap_mk H).continuous_iff.mpr ?_,fun _ => rfl⟩
  exact trace_character_continuous.comp (continuous_const.mul continuous_id)

variable [Countable F]
theorem trace_frequency_zero {μ : Measure A} [μ.IsAddLeftInvariant] {s : Set A}
    (hs : IsAddFundamentalDomain F s μ) {a : F} (ha : a ≠ 0) :
    (∫ x in s, ψ (ι a * x) ∂μ) = 0 := by
  obtain ⟨hadd,_,⟨y,hy⟩,_⟩ := mixed_global_trace (Classical.arbitrary (InfinitePlace F))
  let b := ι a⁻¹ * y
  have he : ι a * b = y := by
    unfold b
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ ha,map_one,one_mul]
  obtain ⟨τ,hτ,ht⟩ := domain_translations hs b
  let f := fun x : A => ψ (ι a * x)
  have hc : Continuous f := trace_character_continuous.comp (continuous_const.mul continuous_id)
  have eq : (∫ x in s, f x ∂μ) = (∫ x in s, f x ∂μ) * ψ y := by
    calc
      _ = ∫ x in s, f (τ x) ∂μ := by
        have h := integral_map (μ:=μ.restrict s) hτ.measurable.aemeasurable hc.aestronglyMeasurable
        rwa [hτ.map_eq] at h
      _ = _ := by
        rw [← integral_mul_const]
        refine integral_congr_ae ?_
        filter_upwards [ht] with x hx
        obtain ⟨c,hc⟩ := hx
        unfold f
        rw [hc,trace_frequency_period,mul_add,he,hadd]
  exact (mul_eq_zero.mp (show (∫ x in s, f x ∂μ) * (ψ y - 1) = 0 by
    rw [mul_sub,mul_one,← eq,sub_self])).resolve_right (sub_ne_zero.mpr hy)

theorem trace_orthogonality {μ : Measure A} [μ.IsAddLeftInvariant] {s : Set A}
    [IsFiniteMeasure (μ.restrict s)] (hs : IsAddFundamentalDomain F s μ) (a b : F) :
    Integrable (fun x => ψ (ι a*x) * star (ψ (ι b*x))) (μ.restrict s) ∧
    (∫ x in s, ψ (ι a*x) * star (ψ (ι b*x)) ∂μ) =
      if a = b then ((μ.restrict s).real Set.univ : ℂ) else 0 := by
  have h := (mixed_global_trace (Classical.arbitrary (InfinitePlace F))).2.2.2.2
  simp_rw [← h,← sub_mul,← map_sub]
  constructor
  · have hc : Continuous (fun x : A => ψ (ι (a-b)*x)) :=
      trace_character_continuous.comp (continuous_const.mul continuous_id)
    have hu := (mixed_global_trace (Classical.arbitrary (InfinitePlace F))).2.2.2.1
    exact (integrable_const (μ:=μ.restrict s) (1:ℂ)).mono hc.aestronglyMeasurable
      (Eventually.of_forall fun x => by simp [hu])
  by_cases e : a = b
  · rw [if_pos e,e,sub_self]
    have h0 : ψ 0 = 1 := by simpa using mixed_trace_diagonal (0:F)
    simp [h0,integral_const,Complex.real_smul]
  rw [if_neg e,trace_frequency_zero hs (sub_ne_zero.mpr e)]

end QuadraticTwists.Hilbert.Hecke
