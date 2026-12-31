import Manin.BigTail
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Positivity

/-! Theorem 10.1, Step 1. A countable union estimate combines the
simultaneous estimates at good places with tightness at finitely many
remaining places. Finiteness is required only for the height balls. -/

namespace Manin

open MeasureTheory Set Filter Topology

variable {G ι : Type*} [MeasurableSpace G] [Countable ι]

theorem big_union_bound (μ : Measure G) {V : Set G} (hv : μ V ≠ ⊤)
    (E : ι → Set G) (he : ∀ i, E i ⊆ V) {a : ι → ℝ} (hp : ∀ i, 0 ≤ a i)
    (ha : Summable a) (hb : ∀ i, μ.real (E i) ≤ a i * μ.real V) :
    μ.real (⋃ i, E i) ≤ (∑' i, a i) * μ.real V := by
  have h : μ (⋃ i, E i) ≤ ENNReal.ofReal ((∑' i, a i) * μ.real V) := by
    rw [← ha.tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg
      (fun i => mul_nonneg (hp i) measureReal_nonneg) (ha.mul_right _)]
    apply (measure_iUnion_le E).trans
    apply ENNReal.tsum_le_tsum
    intro i
    exact (ofReal_measureReal (measure_ne_top_of_subset (he i) hv)).symm.le.trans
      (ENNReal.ofReal_le_ofReal (hb i))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (tsum_nonneg hp) measureReal_nonneg))

theorem big_union_split (μ : Measure G) {V : Set G} (hv : μ V ≠ ⊤)
    (s : Finset ι) (E D : ι → Set G) (he : ∀ i, E i ⊆ V) (hd : ∀ i, D i ⊆ V)
    {a : ι → ℝ} (hp : ∀ i, 0 ≤ a i) (ha : Summable a)
    {δ ε : ℝ} (hδ : (s.card : ℝ) * δ ≤ ε / 2)
    (ht : (∑' i : {i // i ∉ s}, a i.val) ≤ ε / 2)
    (hl : ∀ i ∈ s, μ.real (E i) ≤ δ * μ.real V)
    (hb : ∀ i ∉ s, μ.real (D i) ≤ a i * μ.real V)
    {U : Set G} (hu : U ⊆ (⋃ i ∈ s, E i) ∪ ⋃ i : {i // i ∉ s}, D i.val) :
    μ.real U ≤ ε * μ.real V := by
  have hsub : ((⋃ i ∈ s, E i) ∪ ⋃ i : {i // i ∉ s}, D i.val) ⊆ V :=
    union_subset (iUnion_subset fun i => iUnion_subset fun _ => he i)
      (iUnion_subset fun i => hd i.val)
  apply (measureReal_mono hu (measure_ne_top_of_subset hsub hv)).trans
  apply (measureReal_union_le _ _).trans
  have hf : μ.real (⋃ i ∈ s, E i) ≤ ε / 2 * μ.real V := by
    apply (measureReal_biUnion_finset_le s E).trans
    apply (Finset.sum_le_sum hl).trans
    rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hδ measureReal_nonneg
  have hi : μ.real (⋃ i : {i // i ∉ s}, D i.val) ≤ ε / 2 * μ.real V := by
    apply (big_union_bound μ hv (fun i : {i // i ∉ s} => D i.val)
      (fun i => hd i.val) (fun i => hp i.val)
      (ha.comp_injective Subtype.val_injective) (fun i => hb i.val i.property)).trans
    exact mul_le_mul_of_nonneg_right ht measureReal_nonneg
  exact (add_le_add hf hi).trans_eq (by rw [← add_mul,add_halves])

variable {Z : Type*} [TopologicalSpace Z] {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]

/-- It suffices to have compact sets containing the products in which
finitely many integral reference sets are replaced by local compact sets.
The threshold in the bad-base estimate is uniform in the good place. -/
theorem big_projected_tight_of_boxes (μ : Measure G) (π : G → Z) (V : ℝ → Set G)
    (p : ∀ i, Z → Y i) (U : ∀ i, Set (Y i)) (s₀ : Finset ι)
    (hbox : ∀ s : Finset ι, s₀ ⊆ s → ∀ K : ∀ i, Set (Y i), (∀ i, IsCompact (K i)) →
      ∃ C : Set Z, IsCompact C ∧ ∀ z, (∀ i ∈ s, p i z ∈ K i) →
        (∀ i ∉ s, p i z ∈ U i) → z ∈ C)
    (hv : ∀ᶠ B in atTop, μ (V B) ≠ ⊤)
    (hl : ∀ i, BigProjectedTight μ (p i ∘ π) V)
    {a : ι → ℝ} (hp : ∀ i, 0 ≤ a i) (ha : Summable a)
    (hb : ∀ᶠ B in atTop, ∀ i ∉ s₀,
      μ.real (V B ∩ (p i ∘ π) ⁻¹' (U i)ᶜ) ≤ a i * μ.real (V B)) :
    BigProjectedTight μ π V := by
  classical
  intro ε hε
  have hsmall : ∀ᶠ s : Finset ι in atTop, (∑' i : {i // i ∉ s}, a i.val) < ε / 2 :=
    (tendsto_tsum_compl_atTop_zero a).eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨s,hs,ht⟩ := ((eventually_ge_atTop s₀).and hsmall).exists
  let δ := (ε / 2) / ((s.card : ℝ) + 1)
  have hpos : 0 < δ := by unfold δ; positivity
  have hδ : (s.card : ℝ) * δ ≤ ε / 2 := by
    apply (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hpos.le).trans
    change ((s.card : ℝ) + 1) * (ε / 2 / ((s.card : ℝ) + 1)) ≤ ε / 2
    exact (mul_div_cancel₀ _ (by positivity : (s.card : ℝ) + 1 ≠ 0)).le
  choose K hk he using fun i => hl i δ hpos
  obtain ⟨C,hc,hC⟩ := hbox s hs K hk
  refine ⟨C,hc,?_⟩
  have hfin : ∀ᶠ B in atTop, ∀ i ∈ s,
      μ.real (V B ∩ (p i ∘ π) ⁻¹' (K i)ᶜ) ≤ δ * μ.real (V B) :=
    (eventually_all_finset s).mpr fun i _ => he i
  filter_upwards [hv,hfin,hb] with B hV hE hD
  refine big_union_split μ hV s (fun i => V B ∩ (p i ∘ π) ⁻¹' (K i)ᶜ)
    (fun i => V B ∩ (p i ∘ π) ⁻¹' (U i)ᶜ) (fun _ => inter_subset_left)
    (fun _ => inter_subset_left) hp ha hδ ht.le hE
    (fun i hi => hD i (fun hi₀ => hi (hs hi₀))) ?_
  rintro g ⟨hg,hn⟩
  by_contra h
  apply hn
  apply hC
  · intro i hi
    by_contra hx
    exact h (Or.inl (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,hg,hx⟩⟩))
  · intro i hi
    by_contra hx
    exact h (Or.inr (mem_iUnion.mpr ⟨⟨i,hi⟩,hg,hx⟩))

end Manin
