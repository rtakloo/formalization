import HilbertKernelDescent
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! §24, Hexagon v1, lines 5522–5529. A compact-pair majorant on
the whole group bounds the geometric sum over the discrete subgroup.
The enlarged compact pair absorbs the right translation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Filter Topology
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]

/-- A compact neighborhood of one has disjoint left translates by Γ
after shrinking. Express the translates as preimages for Haar invariance. -/
theorem disjoint_windows :
    ∃ U : Set G, IsCompact U ∧ U ∈ 𝓝 (1 : G) ∧
      Pairwise (Function.onFun Disjoint (fun γ : Γ => {g : G | (γ : G)⁻¹ * g ∈ U})) := by
  have ho : IsOpen ({1} : Set Γ) := isOpen_discrete _
  obtain ⟨V,hV,hΓ⟩ := isOpen_induced_iff (f := fun a : Γ => (a : G)) |>.mp ho
  have hv : (1 : G) ∈ V := by
    change (1 : Γ) ∈ (fun a : Γ => (a : G)) ⁻¹' V
    rw [hΓ]
    exact Set.mem_singleton _
  have hn : {z : G × G | z.1 * z.2⁻¹ ∈ V} ∈ 𝓝 ((1 : G), (1 : G)) :=
    (hV.preimage (continuous_fst.mul continuous_snd.inv)).mem_nhds (by simpa)
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨U,hU,h1,hsub⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (inter_mem hA hB))
  refine ⟨U,hU,mem_interior_iff_mem_nhds.mp h1,?_⟩
  intro a b hab
  apply Set.disjoint_left.mpr
  intro g ha hb
  have hg : (a : G)⁻¹ * g * ((b : G)⁻¹ * g)⁻¹ ∈ V :=
    hAB (show ((a : G)⁻¹ * g, (b : G)⁻¹ * g) ∈ A ×ˢ B from
      ⟨(interior_subset (hsub ha)).1, (interior_subset (hsub hb)).2⟩)
  have he : a⁻¹ * b ∈ (fun r : Γ => (r : G)) ⁻¹' V := by
    simpa [mul_assoc] using hg
  rw [hΓ, Set.mem_singleton_iff, inv_mul_eq_one] at he
  exact hab he

variable [MeasurableSpace G] {μ : Measure G} {f : G → ℂ}

/-- The arithmetic input still required: on every compact set of pairs
a single integrable function bounds all translates for every group element. -/
def PairMajorant (μ : Measure G) (f : G → ℂ) : Prop :=
  ∀ C : Set (G × G), IsCompact C → ∃ M : G → ℝ, Integrable M μ ∧
    ∀ z ∈ C, ∀ g : G, ‖f (z.1⁻¹ * (g * z.2))‖ ≤ M g

omit [LocallyCompactSpace G] in
theorem thickened_majorant (h : PairMajorant μ f) {C : Set (G × G)} (hc : IsCompact C)
    {U : Set G} (hu : IsCompact U) :
    ∃ M : G → ℝ, Integrable M μ ∧ ∀ z ∈ C, ∀ a : G, ∀ g : G, a⁻¹ * g ∈ U →
      ‖f (z.1⁻¹ * (a * z.2))‖ ≤ M g := by
  let T := fun p : (G × G) × G => (p.1.1,p.2⁻¹ * p.1.2)
  have ht : Continuous T := by unfold T; fun_prop
  obtain ⟨M,hM,hm⟩ := h _ ((hc.prod hu).image ht)
  refine ⟨M,hM,?_⟩
  intro z hz a g hg
  have hb := hm _ (Set.mem_image_of_mem T
    (show (z,a⁻¹ * g) ∈ C ×ˢ U from ⟨hz,hg⟩)) g
  simpa [T, mul_assoc] using hb

variable [T2Space G] [OpensMeasurableSpace G] [MeasurableMul G]
    [Countable Γ] [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- Average the enlarged majorant over the disjoint windows γU. -/
theorem window_majorant (h : PairMajorant μ f) {C : Set (G × G)} (hc : IsCompact C) :
    ∃ b : Γ → ℝ, Summable b ∧ ∀ γ : Γ, ∀ z ∈ C, ‖f (z.1⁻¹ * (γ • z.2))‖ ≤ b γ := by
  obtain ⟨U,hu,h1,hd⟩ := disjoint_windows Γ
  obtain ⟨M,hM,hm⟩ := thickened_majorant h hc hu
  let W := fun γ : Γ => {g : G | (γ : G)⁻¹ * g ∈ U}
  have hw (γ : Γ) : MeasurableSet (W γ) :=
    (measurePreserving_mul_left μ (γ : G)⁻¹).measurable hu.measurableSet
  have he (γ : Γ) : μ (W γ) = μ U :=
    (measurePreserving_mul_left μ (γ : G)⁻¹).measure_preimage hu.measurableSet.nullMeasurableSet
  have hp : 0 < μ.real U := ENNReal.toReal_pos
    (Measure.measure_pos_of_mem_nhds μ h1).ne' hu.measure_lt_top.ne
  refine ⟨_, (hasSum_integral_iUnion hw hd hM.integrableOn).summable.div_const (μ.real U),?_⟩
  intro γ z hz
  apply (le_div_iff₀ hp).mpr
  have hi := setIntegral_ge_of_const_le (hw γ) ((he γ).trans_ne hu.measure_lt_top.ne)
    (hm z hz γ) hM.integrableOn
  simpa only [Measure.real, he] using hi

end QuadraticTwists.Hilbert.Hecke
