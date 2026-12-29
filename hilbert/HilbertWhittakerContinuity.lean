import HilbertPeriodicIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! §24. Joint continuity and periodicity give uniform control on the
whole additive group by the tube lemma on a compact set meeting each
orbit. The chosen fundamental domain itself need not be bounded. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Set
variable {Γ G : Type} [AddGroup Γ] [Countable Γ] [MeasurableSpace Γ]
    [AddCommGroup G] [MeasurableSpace G] [AddAction Γ G] [MeasurableVAdd Γ G]
    [TopologicalSpace G] [T2Space G] [IsTopologicalAddGroup G]
    [BorelSpace G] [MeasurableAdd G]
    {μ : Measure G} [VAddInvariantMeasure Γ G μ] [μ.IsAddLeftInvariant] [μ.Regular]
    {s : Set G} (hs : IsAddFundamentalDomain Γ s μ)
    (vol : (μ.restrict s).real univ = 1)
    (shift : ∀ (γ : Γ) (x y : G), γ +ᵥ (x+y) = (γ +ᵥ x)+y)
    {Z : Type} [TopologicalSpace Z] {f : Z × G → ℂ}
    (hf : Continuous f) (hp : ∀ z (γ : Γ) x, f (z,γ +ᵥ x) = f (z,x))
open Filter
open scoped Topology ComplexConjugate

include hf hp in
omit [Countable Γ] [MeasurableSpace Γ] [AddCommGroup G] [MeasurableSpace G] [MeasurableVAdd Γ G]
    [T2Space G] [IsTopologicalAddGroup G] [BorelSpace G] [MeasurableAdd G] in
theorem periodic_uniform_parameter {K : Set G} (hK : IsCompact K)
    (hcover : ∀ x : G, ∃ γ : Γ, γ +ᵥ x ∈ K)
    (z : Z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 z, ∀ x, ‖f (w,x) - f (z,x)‖ < ε := by
  let D : Z × G → ℝ := fun p => ‖f p - f (z,p.2)‖
  have hd : Continuous D :=
    (hf.sub (hf.comp (continuous_const.prodMk continuous_snd))).norm
  have h : ({z} : Set Z) ×ˢ K ⊆ D ⁻¹' Iio ε := by
    rintro ⟨w,x⟩ ⟨(rfl : w = z),_⟩
    simp [D,hε]
  obtain ⟨U,V,hU,_,hz,hV,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK (isOpen_Iio.preimage hd) h
  refine eventually_of_mem (hU.mem_nhds (singleton_subset_iff.mp hz)) fun w hw x => ?_
  obtain ⟨γ,hγ⟩ := hcover x
  rw [← hp w γ x,← hp z γ x]
  exact hUV (mk_mem_prod hw (hV hγ))

variable {ψ : G → ℂ} (hm : Measurable ψ) (hn : ∀ x, ‖ψ x‖ = 1)
include hs vol shift hf hp hm hn

theorem periodic_twist_integrable (z : Z) :
    Integrable (fun x => conj (ψ x) * f (z,x)) (μ.restrict s) := by
  have hc : Continuous (fun x => f (z,x)) := hf.comp (continuous_const.prodMk continuous_id)
  have hi := periodic_integrable hs vol shift hc (hp z)
  apply hi.norm.mono' ((Complex.continuous_conj.measurable.comp hm).mul hc.measurable).aestronglyMeasurable
  exact Eventually.of_forall fun x => by simp [norm_mul,hn]

theorem periodic_twist_continuous :
    Continuous (fun z => ∫ x in s, conj (ψ x) * f (z,x) ∂μ) := by
  letI : IsFiniteMeasure (μ.restrict s) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,volume_one_iff.mp vol]
    exact ENNReal.one_lt_top⟩
  obtain ⟨K,hK,hcover⟩ := periodic_cover hs vol shift
  have hi := periodic_twist_integrable hs vol shift hf hp hm hn
  refine continuous_iff_continuousAt.mpr fun z => Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [periodic_uniform_parameter hf hp hK hcover z (half_pos hε)] with w hw
  rw [dist_eq_norm,← integral_sub (hi w) (hi z)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le_const (C:=ε/2) ?_) ?_
  · exact Eventually.of_forall fun x => by
      simp only [← mul_sub,norm_mul,Complex.norm_conj,hn,one_mul]
      exact (hw x).le
  · rw [vol,mul_one]
    exact half_lt_self hε

end QuadraticTwists.Hilbert.Hecke
