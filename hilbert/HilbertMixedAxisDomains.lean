import HilbertMixedDomainValue
import HilbertDiagonalIsolation
import Mathlib.Topology.Compactness.Lindelof

/-! §25, v1 lines 5669–5678. Construct measurable transversals for both
rational actions using the product formula and countably many open charts.
These domains work for every normalization of the ambient measures. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Set Topology
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem mixed_axis_selector {X G : Type} [Nonempty X] [TopologicalSpace X]
    [SigmaCompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [AddGroup G] [AddAction G X] (hc : ∀ g : G, Continuous (fun x : X => g +ᵥ x))
    (R : Set (X × X)) (ho : IsOpen R) (hr : ∀ x, (x,x) ∈ R)
    (hi : ∀ (g : G) (x : X), (g +ᵥ x,x) ∈ R → g = 0) :
    ∃ s : Set X, MeasurableSet s ∧ ∀ μ : Measure X, IsAddFundamentalDomain G s μ := by
  have chart (x : X) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ×ˢ U ⊆ R := by
    obtain ⟨a,ha,b,hb,h⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds (hr x))
    exact ⟨interior (a ∩ b),isOpen_interior,mem_interior_iff_mem_nhds.mpr (Filter.inter_mem ha hb),
      fun z hz => h ⟨(interior_subset hz.1).1,(interior_subset hz.2).2⟩⟩
  choose V hv hx hvv using chart
  obtain ⟨T,ht,hT⟩ := isLindelof_univ.elim_countable_subcover V hv
    (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  have cover (x : X) := mem_iUnion₂.mp (hT (mem_univ x))
  obtain ⟨a,ha,_⟩ := cover (Classical.arbitrary X)
  obtain ⟨f,hf⟩ := ht.exists_surjective ⟨a,ha⟩
  let U := fun n => V (f n)
  let H := fun n => ⋃ m < n, ⋃ g : G, (fun x : X => g +ᵥ x) ⁻¹' U m
  let s := ⋃ n, U n \ H n
  have hm : MeasurableSet s := MeasurableSet.iUnion fun n => (hv _).measurableSet.diff
    (isOpen_iUnion fun m => isOpen_iUnion fun _ => isOpen_iUnion fun g =>
      (hv _).preimage (hc g)).measurableSet
  refine ⟨s,hm,fun μ => IsAddFundamentalDomain.mk' hm.nullMeasurableSet ?_⟩
  intro x
  have h : ∃ n, ∃ g : G, g +ᵥ x ∈ U n := by
    obtain ⟨b,hb,e⟩ := cover x
    obtain ⟨n,hn⟩ := hf ⟨b,hb⟩
    exact ⟨n,0,by rw [zero_vadd]; unfold U; rw [hn]; exact e⟩
  obtain ⟨g,hg⟩ := Nat.find_spec h
  refine ⟨g,mem_iUnion.mpr ⟨_,hg,?_⟩,?_⟩
  · intro he
    obtain ⟨m,lt,hm⟩ := mem_iUnion₂.mp he
    obtain ⟨b,hb⟩ := mem_iUnion.mp hm
    exact Nat.find_min h lt ⟨b+g,by rw [add_vadd]; exact hb⟩
  intro b hb
  obtain ⟨m,hb,hm⟩ := mem_iUnion.mp hb
  have he : Nat.find h = m := (Nat.find_min' h ⟨b,hb⟩).eq_or_lt.resolve_right fun lt =>
    hm (mem_iUnion₂.mpr ⟨_,lt,mem_iUnion.mpr ⟨g-b,by
      change (g-b) +ᵥ b +ᵥ x ∈ U _
      rw [← add_vadd,sub_add_cancel]; exact hg⟩⟩)
  apply sub_eq_zero.mp
  apply hi (b-g) (g +ᵥ x)
  rw [← add_vadd,sub_add_cancel]
  exact hvv (f m) ⟨hb,he ▸ hg⟩

variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "ι" => algebraMap F A
attribute [local instance] adelicMeas adelicBorel axisAction mixedTorusAction mixedTorusVAdd
  mixedIdeleMeas mixedIdeleBorel

omit [IsTotallyReal F] in
theorem mixed_axis_window :
    ∃ W : Set A, IsOpen W ∧ 0 ∈ W ∧ ∀ x : F, ι x ∈ W → x = 0 := by
  let B := {x : InfiniteAdeleRing F | ∀ j, ‖x j‖ < 1}
  have ho : IsOpen B := by
    simp only [B,Set.setOf_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (continuous_apply j).norm continuous_const
  refine ⟨((cylinder ∅ : AddSubgroup A) : Set A) ∩ Prod.fst ⁻¹' B,
    (cylinder_open (F:=F) ∅).inter (ho.preimage continuous_fst),
    ?_,?_⟩
  · constructor
    · exact (cylinder ∅ : AddSubgroup A).zero_mem
    intro j
    change ‖(0 : j.Completion)‖ < 1
    simp
  intro x hx
  apply small_at_all_places
  · intro w
    rw [← FinitePlace.norm_embedding_eq]
    exact (completion_le _ _).mpr (hx.1 w.maximalIdeal (by simp))
  intro j
  exact lt_of_eq_of_lt (InfinitePlace.Completion.norm_coe j ((WithAbs.equiv j.1).symm x)).symm (hx.2 j)

variable [Countable F]
theorem mixed_axis_domains :
    (∃ s : Set Aˣ, MeasurableSet s ∧ ∀ μ : Measure Aˣ,
      IsAddFundamentalDomain (Additive Fˣ) s μ) ∧
    (∃ t : Set A, MeasurableSet t ∧ ∀ η : Measure A, IsAddFundamentalDomain F t η) := by
  letI := adelic_sigma F
  letI := mixed_idele_sigma F
  obtain ⟨W,ho,hz,hw⟩ := mixed_axis_window F
  constructor
  · refine mixed_axis_selector (G:=Additive Fˣ)
      (fun g => continuous_const.mul continuous_id)
      ((fun p : Aˣ × Aˣ => (p.1 / p.2).val - 1) ⁻¹' W)
      (ho.preimage ((Units.continuous_val.comp (continuous_fst.div' continuous_snd)).sub continuous_const))
      (fun x => by simpa using hz) ?_
    intro g x hx
    change ((Units.map (ι).toMonoidHom g.toMul * x / x).val - 1) ∈ W at hx
    rw [mul_div_cancel_right] at hx
    apply Additive.toMul.injective
    apply Units.ext
    apply sub_eq_zero.mp
    apply hw
    change ι (g.toMul.val - 1) ∈ W
    rw [map_sub,map_one]
    exact hx
  refine mixed_axis_selector (G:=F) (fun g => continuous_const.add continuous_id)
    ((fun p : A × A => p.1 - p.2) ⁻¹' W)
    (ho.preimage (continuous_fst.sub continuous_snd)) (fun x => by simpa using hz) ?_
  intro g x hx
  apply hw
  change ι g + x - x ∈ W at hx
  rwa [add_sub_cancel_right] at hx

end QuadraticTwists.Hilbert.Hecke
