import HilbertContinuousReps
import HilbertWhittakerContinuity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Topology.ContinuousMap.Compact

/-! §24. For a Baire parameter space, an L²-continuous linear
family of continuous representatives varies uniformly on compact
neighborhoods. We first recover bounds on open sets from almost
everywhere subsequential convergence and full support. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Filter Set
open scoped Topology ComplexConjugate
variable {Y Z : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    {Ω : Measure Y} [Ω.IsOpenPosMeasure] [AddCommGroup Z] [Module ℂ Z]
    [TopologicalSpace Z] [FirstCountableTopology Z]
    (V : Submodule ℂ (Lp ℂ 2 Ω)) (h : ContinuousReps V)
    (T : Z →ₗ[ℂ] V) (hT : Continuous T)

include hT

theorem evaluation_open_bound_closed {U : Set Y} (hU : IsOpen U) (c : ℝ) :
    IsClosed {z | ∀ y ∈ U, ‖evaluation V h y (T z)‖ ≤ c} := by
  refine IsSeqClosed.isClosed ?_
  intro a z ha hz
  have ht : Tendsto (fun n => (T (a n)).val) atTop (𝓝 (T z).val) :=
    ((continuous_subtype_val.comp hT).tendsto z).comp hz
  obtain ⟨φ,_,hφ⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hbound : ∀ᵐ y ∂Ω, y ∈ U → ‖evaluation V h y (T z)‖ ≤ c := by
    have hr : ∀ᵐ y ∂Ω, ∀ n, (T (a n)).val y = evaluation V h y (T (a n)) :=
      ae_all_iff.mpr fun n => evaluation_ae V h _
    have he : ∀ᵐ y ∂Ω, (T z).val y = evaluation V h y (T z) := evaluation_ae V h _
    filter_upwards [hφ,hr,he] with y hy hrep heq
    intro hyU
    rw [← heq]
    apply le_of_tendsto' hy.norm
    intro n
    rw [hrep]
    exact ha (φ n) y hyU
  intro y hy
  by_contra! hlt
  have ho := hU.inter (isOpen_lt (continuous_const (y:=c)) (evaluation_cont V h (T z)).norm)
  obtain ⟨w,⟨hw,hc⟩,hw'⟩ := (Measure.dense_of_ae hbound).inter_open_nonempty _ ho ⟨y,hy,hlt⟩
  exact (not_lt_of_ge (hw' hw)) hc

variable [IsTopologicalAddGroup Z] [ContinuousSMul ℂ Z] [BaireSpace Z]

theorem evaluation_uniform_baire {U : Set Y} (hU : IsOpen U)
    {K : Set Y} (hK : IsCompact K) (hUK : U ⊆ K) (hKU : K ⊆ closure U)
    (z : Z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 z, ∀ y ∈ U, dist (evaluation V h y (T w)) (evaluation V h y (T z)) < ε := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let A : Z →ₗ[ℂ] C(↥K,ℂ) :=
    { toFun := fun w => ⟨fun y => evaluation V h y.val (T w),
          (evaluation_cont V h (T w)).comp continuous_subtype_val⟩
      map_add' := by
        intro w u
        ext y : 1
        change evaluation V h y.val (T (w+u)) = evaluation V h y.val (T w) + evaluation V h y.val (T u)
        rw [map_add,map_add]
      map_smul' := by
        intro c w
        ext y : 1
        change evaluation V h y.val (T (c • w)) = c • evaluation V h y.val (T w)
        rw [map_smul,map_smul] }
  let p := (normSeminorm ℂ C(↥K,ℂ)).comp A
  have hc : Continuous p := by
    apply p.continuous_of_lowerSemicontinuous
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro c
    by_cases hc : 0 ≤ c
    · suffices p ⁻¹' Iic c = {w | ∀ y ∈ U, ‖evaluation V h y (T w)‖ ≤ c} by
        rw [this]
        exact evaluation_open_bound_closed V h T hT hU c
      ext w
      change ‖A w‖ ≤ c ↔ ∀ y ∈ U, ‖evaluation V h y (T w)‖ ≤ c
      rw [ContinuousMap.norm_le _ hc]
      refine ⟨fun h' y hy => h' ⟨y,hUK hy⟩,fun h' y => ?_⟩
      have hh : closure U ⊆ {x | ‖evaluation V h x (T w)‖ ≤ c} :=
        closure_minimal (fun x hx => h' x hx)
          (isClosed_le (evaluation_cont V h (T w)).norm continuous_const)
      exact hh (hKU y.property)
    suffices p ⁻¹' Iic c = ∅ by rw [this]; exact isClosed_empty
    exact eq_empty_iff_forall_not_mem.mpr fun w hw => hc ((norm_nonneg (A w)).trans hw)
  have hh : Tendsto (fun w => p (w-z)) (𝓝 z) (𝓝 0) := by
    simpa using (hc.comp (continuous_id.sub (continuous_const (y:=z)))).tendsto z
  filter_upwards [hh.eventually (gt_mem_nhds hε)] with w hw
  intro y hy
  rw [dist_eq_norm,← map_sub,← map_sub]
  exact lt_of_le_of_lt ((A (w-z)).norm_coe_le_norm ⟨y,hUK hy⟩) hw

theorem evaluation_joint_baire [LocallyCompactSpace Y] :
    Continuous (fun p : Z × Y => evaluation V h p.2 (T p.1)) := by
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨z,y⟩
  obtain ⟨K,hK,hy⟩ := exists_compact_mem_nhds y
  have hu : interior K ∈ 𝓝 y := isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hy)
  refine Metric.continuousAt_iff'.mpr fun ε hε => ?_
  have ha := evaluation_uniform_baire V h T hT isOpen_interior (hK.inter_right isClosed_closure)
    (subset_inter interior_subset subset_closure) inter_subset_right z (half_pos hε)
  have hb := Metric.tendsto_nhds.mp ((evaluation_cont V h (T z)).tendsto y)
    (ε/2) (half_pos hε)
  have hf : Tendsto Prod.fst (𝓝 (z,y)) (𝓝 z) := continuous_fst.tendsto _
  have hs : Tendsto Prod.snd (𝓝 (z,y)) (𝓝 y) := continuous_snd.tendsto _
  filter_upwards [hf.eventually ha,hs.eventually hb,hs hu] with p hp hq hr
  exact lt_of_le_of_lt (dist_triangle _ (evaluation V h p.2 (T z)) _)
    ((add_lt_add (hp p.2 hr) hq).trans_eq (add_halves ε))

end QuadraticTwists.Hilbert.Hecke
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
open scoped ComplexConjugate

/-- A period on continuous representatives is continuous after a
Baire-space insertion, with no L² bound on the period itself. -/
theorem whittakerSlice_continuous
    {Y Z : Type} [TopologicalSpace Y] [LocallyCompactSpace Y]
    [MeasurableSpace Y] {Ω : Measure Y} [Ω.IsOpenPosMeasure]
    [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    [ContinuousSMul ℂ Z] [FirstCountableTopology Z] [BaireSpace Z]
    (V : Submodule ℂ (Lp ℂ 2 Ω)) (h : ContinuousReps V)
    (T : Z →ₗ[ℂ] V) (hT : Continuous T)
    {Γ G : Type} [AddGroup Γ] [Countable Γ] [MeasurableSpace Γ]
    [AddCommGroup G] [MeasurableSpace G] [AddAction Γ G] [MeasurableVAdd Γ G]
    [TopologicalSpace G] [T2Space G] [IsTopologicalAddGroup G]
    [BorelSpace G] [MeasurableAdd G]
    {μ : Measure G} [VAddInvariantMeasure Γ G μ] [μ.IsAddLeftInvariant] [μ.Regular]
    {s : Set G} (hs : IsAddFundamentalDomain Γ s μ)
    (vol : (μ.restrict s).real Set.univ = 1)
    (shift : ∀ (γ : Γ) (x y : G), γ +ᵥ (x+y) = (γ +ᵥ x)+y)
    {ψ : G → ℂ} (hm : Measurable ψ) (hn : ∀ x, ‖ψ x‖ = 1)
    {a : G → Y} (ha : Continuous a) (hp : ∀ (γ : Γ) x, a (γ +ᵥ x) = a x)
    (W : V →ₗ[ℂ] ℂ)
    (hW : ∀ u, W u = ∫ x in s, conj (ψ x) * evaluation V h (a x) u ∂μ) :
    Continuous (W.comp T) := by
  have hj := evaluation_joint_baire V h T hT
  have hf : Continuous (fun p : Z × G => evaluation V h (a p.2) (T p.1)) :=
    hj.comp (continuous_fst.prodMk (ha.comp continuous_snd))
  exact (periodic_twist_continuous hs vol shift hf
    (fun _ γ x => by simp only [hp]) hm hn).congr (fun z => (hW (T z)).symm)

end QuadraticTwists.Hilbert.Hecke
