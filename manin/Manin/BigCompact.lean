import Manin.BigUnion
import Mathlib.Topology.Algebra.RestrictedProduct

/-! Theorem 10.1, Step 1. A box with compact coordinate sets and the
integral reference sets outside finitely many places is compact in the
restricted-product topology. The principal stage supplies the topology
needed for the inclusion of the compact box. -/

namespace Manin

open MeasureTheory Set Filter

variable {ι : Type*} {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]
    (U : ∀ i, Set (Y i))

theorem big_compact_box (s : Finset ι) (hu : ∀ i ∉ s, IsCompact (U i))
    (K : ∀ i, Set (Y i)) (hk : ∀ i, IsCompact (K i)) :
    ∃ C : Set (RestrictedProduct Y U cofinite), IsCompact C ∧
      ∀ z : RestrictedProduct Y U cofinite, (∀ i ∈ s, z i ∈ K i) →
        (∀ i ∉ s, z i ∈ U i) → z ∈ C := by
  classical
  let D : ∀ i, Set (Y i) := fun i => if i ∈ s then K i else U i
  have hd (i : ι) : IsCompact (D i) := by
    unfold D
    split
    · exact hk i
    · exact hu i (by assumption)
  let Q := (Set.univ : Set ι).pi D
  have hq : IsCompact Q := isCompact_univ_pi hd
  letI : CompactSpace Q := isCompact_iff_compactSpace.mp hq
  let S := (s : Set ι)ᶜ
  have hs : cofinite ≤ principal S := le_principal_iff.mpr s.finite_toSet.compl_mem_cofinite
  let f : Q → RestrictedProduct Y U (principal S) := fun q =>
    ⟨q.val,by
      apply Filter.eventually_principal.mpr
      intro i hi
      have h : q.val i ∈ D i := q.property i (mem_univ i)
      simpa only [D,if_neg (show i ∉ s from hi)] using h⟩
  have hf : Continuous f := RestrictedProduct.continuous_rng_of_principal.mpr
    (show Continuous (fun q : Q => q.val) from continuous_subtype_val)
  let j := RestrictedProduct.inclusion Y U hs
  have hj : Continuous j := RestrictedProduct.continuous_inclusion hs
  refine ⟨Set.range (j ∘ f),isCompact_range (hj.comp hf),?_⟩
  intro z hz hz'
  have hzQ : (fun i => z i) ∈ Q := by
    intro i _
    unfold D
    split
    · exact hz i (by assumption)
    · exact hz' i (by assumption)
  exact ⟨⟨fun i => z i,hzQ⟩,rfl⟩

theorem big_projected_tight [Countable ι] {G : Type*} [MeasurableSpace G] (μ : Measure G)
    (π : G → RestrictedProduct Y U cofinite) (V : ℝ → Set G)
    (s₀ : Finset ι) (hu : ∀ i ∉ s₀, IsCompact (U i))
    (hv : ∀ᶠ B in atTop, μ (V B) ≠ ⊤)
    (hl : ∀ i, BigProjectedTight μ (fun g => π g i) V)
    {a : ι → ℝ} (hp : ∀ i, 0 ≤ a i) (ha : Summable a)
    (hb : ∀ᶠ B in atTop, ∀ i ∉ s₀,
      μ.real (V B ∩ (fun g => π g i) ⁻¹' (U i)ᶜ) ≤ a i * μ.real (V B)) :
    BigProjectedTight μ π V := by
  exact big_projected_tight_of_boxes μ π V (fun i z => z i) U s₀
    (fun s hs => big_compact_box U s (fun i hi => hu i (fun hi₀ => hi (hs hi₀))))
    hv hl hp ha hb

end Manin
