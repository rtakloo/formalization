import Manin.Motion
import Manin.BigBase
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Separation.Hausdorff

/-! Theorem 10.1 and Proposition 11.2. Right translation of m by k
moves the ambient point ι(m)s by s⁻¹ι(k)s. This element acts on the
ambient compactification even when the subgroup is not normal. -/

namespace Manin
open MeasureTheory Set Topology

section Conjugation

variable {O N : Type*} [Group O] [Group N] (ι : O →* N) (s : N)

theorem big_conjugate_mul (g k : O) :
    ι (g*k) * s = ι g * s * (s⁻¹ * ι k * s) := by
  simp only [map_mul,mul_assoc,mul_inv_cancel_left]

variable [TopologicalSpace O] [TopologicalSpace N] [IsTopologicalGroup N]
    {C : Type*} [TopologicalSpace C]

theorem big_conjugate_ratios {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {h : N → P → V} {orbit : N → P → C}
    (hι : Continuous ι) (hr : LocalMetricRatios h orbit) :
    LocalMetricRatios (fun g => h (ι g * s)) (fun g => orbit (ι g * s)) := by
  let j := fun k => s⁻¹ * ι k * s
  have hj : Continuous j := (continuous_const.mul hι).mul continuous_const
  intro L hL
  obtain ⟨n,v,ρ,hρ,hp,h1,hd⟩ := hr (j '' L) (hL.image hj)
  refine ⟨n,v,fun i z => ρ i (j z.1,z.2),
    fun i => (hρ i).comp ((hj.comp continuous_fst).prodMk continuous_snd),
    fun i z => hp i (j z.1,z.2),?_,?_⟩
  · intro i y
    simp [j,h1]
  · intro k hk g x
    change h (ι (g*k) * s) x - h (ι g * s) x = _
    rw [big_conjugate_mul]
    exact hd (j k) (mem_image_of_mem j hk) (ι g * s) x

theorem big_conjugate_metric {H : O → ℝ} {height : N → ℝ} {orbit : N → C}
    (hι : Continuous ι) (hH : ∀ g, H g = height (ι g * s))
    (hr : LocalMetricRatios (fun g (_ : Unit) => Real.log (height g)) (fun g _ => orbit g)) :
    LocalMetricRatios (fun g (_ : Unit) => Real.log (H g)) (fun g _ => orbit (ι g * s)) := by
  simpa only [hH] using big_conjugate_ratios ι s hι hr

theorem big_conjugate_orbit {ξ : N → C} {a : N × C → C}
    (hι : Continuous ι) (ha : Continuous a) (he : ∀ g k, ξ (g*k) = a (k,ξ g)) :
    Continuous (fun p : O × C => a (s⁻¹ * ι p.1 * s,p.2)) ∧
    ∀ g k, ξ (ι (g*k) * s) = a (s⁻¹ * ι k * s,ξ (ι g * s)) := by
  refine ⟨ha.comp (((continuous_const.mul (hι.comp continuous_fst)).mul
    continuous_const).prodMk continuous_snd),?_⟩
  intro g k
  rw [big_conjugate_mul,he]

end Conjugation

variable {X Y : Type*} [TopologicalSpace Y]

noncomputable def bigClosureMap (η : X → Y) (x : X) : ↥(closure (range η)) :=
  ⟨η x,subset_closure (mem_range_self x)⟩

theorem big_closure_compact [CompactSpace Y] (η : X → Y) :
    CompactSpace ↥(closure (range η)) :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

theorem big_closure_open [TopologicalSpace X] {η : X → Y}
    (hη : IsEmbedding η) (hl : IsLocallyClosed (range η)) :
    IsOpenEmbedding (bigClosureMap η) := by
  refine ⟨hη.codRestrict (closure (range η)) (fun x => subset_closure (mem_range_self x)),?_⟩
  have he : range (bigClosureMap η) =
      (Subtype.val : ↥(closure (range η)) → Y) ⁻¹' range η := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact mem_range_self x
    · rintro ⟨x,hx⟩
      exact ⟨x,Subtype.ext hx⟩
  rw [he]
  exact hl.isOpen_preimage_val_closure

section Action

variable {O N D : Type*} [Group O] [Group N] [TopologicalSpace O] [TopologicalSpace N]
    [IsTopologicalGroup N] (ι : O →* N) (s : N) {ξ : N → Y}

/-- A closed subgroup translated into the open orbit is open in its
own closure. In particular the local embedding can be used in §6. -/
theorem big_conjugate_open (hι : IsClosedEmbedding ι) (hξ : IsOpenEmbedding ξ) :
    IsOpenEmbedding (bigClosureMap (fun g => ξ (ι g * s))) := by
  have hi : IsClosedEmbedding (fun g => ι g * s) :=
    (Homeomorph.mulRight s).isClosedEmbedding.comp hι
  refine big_closure_open (η := ξ ∘ (fun g => ι g * s)) (hξ.isEmbedding.comp hi.isEmbedding) ?_
  rw [range_comp]
  exact hi.isClosed_range.isLocallyClosed.image hξ.isEmbedding.isInducing
    hξ.isOpen_range.isLocallyClosed

variable [Group D] [TopologicalSpace D] [T2Space Y]

/-- The ambient equivariance identity on points determines a continuous
right action on the closure. The global group acts through r. -/
theorem big_closure_action {η : O → Y} {a : O × Y → Y}
    (r : D →* O) (hr : Continuous r) (ha : Continuous a)
    (he : ∀ g k, η (g*k) = a (k,η g)) :
    ∃ b : D × ↥(closure (range η)) → ↥(closure (range η)),
      Continuous b ∧
      (∀ g k, bigClosureMap η (r (g*k)) = b (k,bigClosureMap η (r g))) ∧
      (∀ y, b (1,y) = y) ∧ (∀ g k y, b (g*k,y) = b (k,b (g,y))) := by
  let f := fun (k : D) (y : Y) => a (r k,y)
  have hc (k : D) : Continuous (f k) := ha.comp (continuous_const.prodMk continuous_id)
  have hf (g : O) (k : D) : η (g * r k) = f k (η g) := he g _
  have hm (k : D) : MapsTo (f k) (range η) (range η) := by
    rintro _ ⟨g,rfl⟩
    exact ⟨g * r k,hf g k⟩
  let b := fun p : D × ↥(closure (range η)) =>
    (⟨f p.1 p.2.val,(hm p.1).closure (hc p.1) p.2.property⟩ : ↥(closure (range η)))
  refine ⟨b,?_,?_,?_,?_⟩
  · have hcont : Continuous (fun p : D × ↥(closure (range η)) => f p.1 p.2.val) :=
      ha.comp ((hr.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
    exact hcont.subtype_mk (fun p => (hm p.1).closure (hc p.1) p.2.property)
  · intro g k
    apply Subtype.ext
    change η (r (g*k)) = f k (η (r g))
    rw [map_mul,hf]
  · intro y
    have h1 : EqOn (f 1) id (range η) := by
      rintro _ ⟨g,rfl⟩
      simpa only [map_one,mul_one,id_eq] using (hf g 1).symm
    exact Subtype.ext (h1.closure (hc 1) continuous_id y.property)
  · intro g k y
    have hmul : EqOn (f (g*k)) (f k ∘ f g) (range η) := by
      rintro _ ⟨t,rfl⟩
      change f (g*k) (η t) = f k (f g (η t))
      rw [← hf t (g*k),← hf t g,← hf (t*r g) k,map_mul,mul_assoc]
    exact Subtype.ext (hmul.closure (hc _) ((hc k).comp (hc g)) y.property)

theorem big_conjugate_action (hι : Continuous ι) (r : D →* O) (hr : Continuous r)
    {a : N × Y → Y} (ha : Continuous a) (he : ∀ g k, ξ (g*k) = a (k,ξ g)) :
    let η := fun g => ξ (ι g * s)
    ∃ b : D × ↥(closure (range η)) → ↥(closure (range η)),
      Continuous b ∧
      (∀ g k, bigClosureMap η (r (g*k)) = b (k,bigClosureMap η (r g))) ∧
      (∀ y, b (1,y) = y) ∧ (∀ g k y, b (g*k,y) = b (k,b (g,y))) := by
  obtain ⟨hc,hf⟩ := big_conjugate_orbit ι s hι ha he
  exact big_closure_action (η := fun g => ξ (ι g * s)) r hr hc hf

end Action

section Deletion

variable [MeasurableSpace X] {η : X → Y} {E : Set Y} {dx μ : Measure X}

theorem big_closure_delete (hE : IsClosed E) (hz : dx (η ⁻¹' E) = 0)
    (hac : μ ≪ dx) :
    IsClosed ((Subtype.val : ↥(closure (range η)) → Y) ⁻¹' E) ∧
    μ ((bigClosureMap η) ⁻¹' (Subtype.val ⁻¹' E)) = 0 :=
  ⟨hE.preimage continuous_subtype_val,hac hz⟩

/-- The deletion is tested in the original local height measure. Raw
nullity on the subgroup suffices, with no boundary mass hypothesis. -/
theorem big_closure_delete_weighted {J Γ : Type*} [Fintype J] [Nonempty J]
    (ℓ κ : J → ℝ) {u : X → J → ℝ} (hμ : μ = bigBaseWeight ℓ κ dx u)
    (hE : IsClosed E) (hz : dx (η ⁻¹' E) = 0)
    {r : Γ → X} {keep : Γ → Prop} (hd : ∀ γ, ¬ keep γ → η (r γ) ∈ E) :
    IsClosed ((Subtype.val : ↥(closure (range η)) → Y) ⁻¹' E) ∧
    μ ((bigClosureMap η) ⁻¹' (Subtype.val ⁻¹' E)) = 0 ∧
    ∀ γ, ¬ keep γ → bigClosureMap η (r γ) ∈ (Subtype.val ⁻¹' E) := by
  have hac : μ ≪ dx := by
    rw [hμ,bigBaseWeight,bumpMeasure]
    exact withDensity_absolutelyContinuous _ _
  exact ⟨(big_closure_delete hE hz hac).1,(big_closure_delete hE hz hac).2,hd⟩

end Deletion
end Manin
