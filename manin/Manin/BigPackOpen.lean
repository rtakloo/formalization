import Manin.BigEscape
import Manin.Motion
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Group.Basic

/-! Theorem 10.1, Step 2. A sufficiently small neighborhood of the
identity separates the translates by rational points. Compact closure
gives a single height distortion constant. -/

namespace Manin
open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {G X : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [LocallyCompactSpace G] [IsTopologicalGroup G]

theorem big_pack_disjoint (i : X → G) (Γ : Subgroup G) [DiscreteTopology Γ]
    (hi : Function.Injective i) (hΓ : ∀ x, i x ∈ Γ) :
    ∃ Ω : Set G, 1 ∈ Ω ∧ IsOpen Ω ∧ IsCompact (closure Ω) ∧
      Pairwise fun x y => Disjoint (bigPackingTranslate i Ω x) (bigPackingTranslate i Ω y) := by
  obtain ⟨U,hU,he⟩ := (isOpen_induced_iff (f := (Subtype.val : Γ → G))).mp
    (isOpen_discrete ({1} : Set Γ))
  have hu : (1 : G) ∈ U := by
    change (1 : Γ) ∈ (Subtype.val : Γ → G) ⁻¹' U
    rw [he]
    exact mem_singleton _
  obtain ⟨V,hV,hdiv⟩ := exists_nhds_split_inv (hU.mem_nhds hu)
  obtain ⟨K,hK,hn⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨Ω,hs,ho,h1⟩ := mem_nhds_iff.mp (inter_mem hV hn)
  have hk : IsCompact (closure Ω) :=
    hK.of_isClosed_subset isClosed_closure
      (closure_minimal (hs.trans inter_subset_right) hK.isClosed)
  refine ⟨Ω,h1,ho,hk,fun x y hxy => Set.disjoint_left.mpr fun z hx hy => hxy (hi ?_)⟩
  have hm := hdiv ((i x)⁻¹ * z) (hs hx).1 ((i y)⁻¹ * z) (hs hy).1
  rw [mul_div_mul_right_eq_div,div_eq_mul_inv,inv_inv] at hm
  let g : Γ := ⟨(i x)⁻¹ * i y,Γ.mul_mem (Γ.inv_mem (hΓ x)) (hΓ y)⟩
  have hg : g ∈ (Subtype.val : Γ → G) ⁻¹' U := hm
  rw [he,mem_singleton_iff] at hg
  exact inv_mul_eq_one.mp (congrArg (Subtype.val : Γ → G) hg)

theorem big_pack_open [MeasurableSpace G] [OpensMeasurableSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (i : X → G) (Γ : Subgroup G) [DiscreteTopology Γ]
    {A : Type*} [TopologicalSpace A] [CompactSpace A] {ξ : G → A} {H : G → ℝ}
    (hi : Function.Injective i) (hΓ : ∀ x, i x ∈ Γ) (hH : ∀ g, 0 < H g)
    (hr : LocalMetricRatios (fun g (_ : Unit) => Real.log (H g)) (fun g _ => ξ g)) :
    ∃ (Ω : Set G) (C : ℝ), 1 ∈ Ω ∧ IsOpen Ω ∧ IsCompact (closure Ω) ∧
      MeasurableSet Ω ∧ μ Ω ≠ ∞ ∧ 0 < μ.real Ω ∧
      (Pairwise fun x y => Disjoint (bigPackingTranslate i Ω x) (bigPackingTranslate i Ω y)) ∧
      0 < C ∧ ∀ x, ∀ k ∈ Ω, H (i x * k) ≤ C * H (i x) := by
  obtain ⟨Ω,h1,hop,hk,hd⟩ := big_pack_disjoint i Γ hi hΓ
  obtain ⟨R,hR⟩ := bounded_variation_of_ratios hr hk
  have hf : μ Ω ≠ ∞ := ((measure_mono subset_closure).trans_lt hk.measure_lt_top).ne
  have hp : 0 < μ.real Ω := ENNReal.toReal_pos (hop.measure_pos μ ⟨1,h1⟩).ne' hf
  refine ⟨Ω,Real.exp R,h1,hop,hk,hop.measurableSet,hf,hp,hd,Real.exp_pos _,?_⟩
  intro x k h
  rw [← Real.log_le_log_iff (hH _) (mul_pos (Real.exp_pos _) (hH _)),
    Real.log_mul (Real.exp_pos _).ne' (hH _).ne',Real.log_exp,← sub_le_iff_le_add]
  exact (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]
    exact hR k (subset_closure h) (i x) ())

end Manin
