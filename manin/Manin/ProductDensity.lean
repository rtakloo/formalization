import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Complex.Basic

/-! §3, Proposition 3.1. Finite products of continuous coordinate tests
span a uniformly dense subspace whenever the projections separate points. -/

namespace Manin

variable {A ι : Type*} [TopologicalSpace A] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] (p : ∀ i, C(A, X i))

/-- Each test uses a finite set of coordinates, with one factor per coordinate. -/
noncomputable def coordinateProducts : Set C(A, ℂ) :=
  {G | ∃ (s : Finset ι) (f : ∀ i, C(X i, ℂ)), ∀ x, G x = ∏ i ∈ s, f i (p i x)}

theorem coordinateProducts_one : (1 : C(A, ℂ)) ∈ coordinateProducts p :=
  ⟨∅, fun _ => 1, fun _ => by rw [ContinuousMap.one_apply, Finset.prod_empty]⟩

/-- Extend both families by the constant one before multiplying them. -/
theorem coordinateProducts_mul {G H : C(A, ℂ)} (hG : G ∈ coordinateProducts p)
    (hH : H ∈ coordinateProducts p) : G * H ∈ coordinateProducts p := by
  classical
  obtain ⟨s, f, hf⟩ := hG
  obtain ⟨t, g, hg⟩ := hH
  let pad := fun (s : Finset ι) (f : ∀ i, C(X i, ℂ)) (i : ι) =>
    if i ∈ s then f i else 1
  have hpad (s r : Finset ι) (hs : s ⊆ r) (f : ∀ i, C(X i, ℂ)) (x : A) :
      (∏ i ∈ s, f i (p i x)) = ∏ i ∈ r, pad s f i (p i x) := by
    calc
      _ = ∏ i ∈ s, pad s f i (p i x) := Finset.prod_congr rfl fun i hi => by simp [pad, hi]
      _ = _ := Finset.prod_subset hs fun i _ hi => by simp [pad, hi]
  refine ⟨s ∪ t, fun i => pad s f i * pad t g i, fun x => ?_⟩
  simp only [ContinuousMap.mul_apply, hf, hg, Finset.prod_mul_distrib]
  rw [hpad s (s ∪ t) Finset.subset_union_left f x, hpad t (s ∪ t) Finset.subset_union_right g x]

theorem coordinateProducts_star {G : C(A, ℂ)} (hG : G ∈ coordinateProducts p) :
    star G ∈ coordinateProducts p := by
  obtain ⟨s, f, hf⟩ := hG
  refine ⟨s, fun i => star (f i), fun x => ?_⟩
  simp only [ContinuousMap.star_apply, hf, star_prod]

noncomputable def coordinateProductAlgebra : StarSubalgebra ℂ C(A, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (coordinateProducts p)
  star_mem' := by
    show Algebra.adjoin ℂ (coordinateProducts p) ≤ star (Algebra.adjoin ℂ (coordinateProducts p))
    exact Algebra.adjoin_le fun _ h => Algebra.subset_adjoin (coordinateProducts_star p h)

theorem coordinateProductAlgebra_span :
    (coordinateProductAlgebra p).toSubalgebra.toSubmodule =
      Submodule.span ℂ (coordinateProducts p) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Set.Subset.trans ?_ Submodule.subset_span
  intro G hG
  exact Submonoid.closure_induction (fun _ h => h) (coordinateProducts_one p)
    (fun _ _ _ _ hf hg => coordinateProducts_mul p hf hg) hG

variable [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    (hp : ∀ x y, x ≠ y → ∃ i, p i x ≠ p i y)

include hp

/-- A single coordinate and Urysohn's lemma suffice to separate two points. -/
theorem coordinateProductAlgebra_separatesPoints : (coordinateProductAlgebra p).SeparatesPoints := by
  classical
  intro x y hxy
  obtain ⟨i, hi⟩ := hp x y hxy
  obtain ⟨g, hg₀, hg₁, _⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
    isClosed_singleton (Set.disjoint_singleton.mpr hi)
  let f : C(X i, ℂ) := ⟨fun z => (g z : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have hf : f.comp (p i) ∈ coordinateProducts p := by
    refine ⟨{i}, Function.update (fun j => (1 : C(X j, ℂ))) i f, fun z => ?_⟩
    simp
  refine ⟨_, ⟨f.comp (p i), Algebra.subset_adjoin hf, rfl⟩, ?_⟩
  have hz : g (p i x) = 0 := hg₀ (Set.mem_singleton _)
  have ho : g (p i y) = 1 := hg₁ (Set.mem_singleton _)
  change (g (p i x) : ℂ) ≠ (g (p i y) : ℂ)
  simp [hz, ho]

variable [CompactSpace A]

/-- Complex Stone-Weierstrass applied to the span of finite products. -/
theorem dense_span_coordinateProducts :
    Dense (Submodule.span ℂ (coordinateProducts p) : Set C(A, ℂ)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← coordinateProductAlgebra_span p]
  exact congrArg (fun B : StarSubalgebra ℂ C(A, ℂ) => B.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      (coordinateProductAlgebra_separatesPoints p hp))

theorem exists_coordinateProduct_approximation (F : C(A, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ G ∈ Submodule.span ℂ (coordinateProducts p), ∀ x, ‖F x - G x‖ < ε := by
  obtain ⟨G,hd,hG⟩ := Metric.dense_iff.mp (dense_span_coordinateProducts p hp) F ε hε
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hd
  exact ⟨G,hG,fun x => ((F-G).norm_coe_le_norm x).trans_lt hd⟩

end Manin
