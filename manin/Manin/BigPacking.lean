import Manin.BigCount
import Mathlib.MeasureTheory.Measure.Real

/-! Theorem 10.1, Step 2. The translates over excluded fibers are
disjoint, have one common mass, and fit into a tail of an enlarged
height ball. All admissible compact sets may be chosen before B. -/
namespace Manin
open Filter Topology MeasureTheory Set

variable {X G : Type*} [MeasurableSpace G] (μ : Measure G) (T : X → Set G)
    (hm : ∀ x, MeasurableSet (T x)) (hf : ∀ x, μ (T x) ≠ ⊤)
    (hd : Pairwise (fun x y => Disjoint (T x) (T y)))
    {v : ℝ} (hv : ∀ x, μ.real (T x) = v)

include hm hf hd hv in
theorem big_packing (s : Finset X) (U : Set G) (hu : μ U ≠ ⊤) (hs : ∀ x ∈ s, T x ⊆ U) :
    (s.card : ℝ) * v ≤ μ.real U := by
  have h : (⋃ x ∈ s, T x) ⊆ U := iUnion₂_subset hs
  have hi : (↑s : Set X).PairwiseDisjoint T := fun _ _ _ _ hne => hd hne
  have he := measureReal_mono (μ := μ) h hu
  rw [measureReal_biUnion_finset hi (fun x _ => hm x) (fun x _ => hf x),
    Finset.sum_congr rfl (fun x _ => hv x),Finset.sum_const,nsmul_eq_mul] at he
  exact he

variable {ι Y J : Type*} [DecidableEq Y] {l : Filter ι} (A : ι → Finset X)
    (q : X → Y) (d : ι → ℝ) (U : J → ι → Set G)
    (hd' : ∀ᶠ b in l, 0 < d b) (hv' : 0 < v)
    (hu : ∀ j, ∀ᶠ b in l, μ (U j b) ≠ ⊤)
    (ht : ∀ δ : ℝ, 0 < δ → ∃ j : J, ∀ᶠ b in l, μ.real (U j b) / d b ≤ δ)
    (hs : ∀ j, ∃ s : Finset Y, ∀ᶠ b in l, ∀ x ∈ A b, q x ∉ s → T x ⊆ U j b)

include hm hf hd hv hd' hv' hu ht hs in
theorem big_count_truncate :
    ∀ ε : ℝ, 0 < ε → ∃ s : Finset Y, ∀ᶠ b in l,
      ((A b).filter fun x => q x ∉ s).card / d b ≤ ε := by
  intro ε hε
  obtain ⟨j,hj⟩ := ht (ε*v) (mul_pos hε hv')
  obtain ⟨s,hs'⟩ := hs j
  refine ⟨s,?_⟩
  filter_upwards [hd',hu j,hj,hs'] with b hb hfin htail hx
  have h := big_packing μ T hm hf hd hv ((A b).filter fun x => q x ∉ s) (U j b)
    hfin (fun x h => hx x (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2)
  refine le_of_mul_le_mul_right ?_ hv'
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right h hb.le).trans htail

end Manin
