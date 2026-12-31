import Manin.ProductDensity

/-! Proposition 11.1. The projective product argument for a compact model
only needs nonnegative real coordinate tests. Their complex span is dense. -/
namespace Manin

variable {A ι : Type*} [TopologicalSpace A] {Y : ι → Type*}
    [∀ v, TopologicalSpace (Y v)] (p : ∀ v, C(A, Y v))

noncomputable def bigNonnegProducts : Set C(A,ℂ) :=
  {G | ∃ (s : Finset ι) (f : ∀ v, C(Y v,ℝ)), (∀ v ∈ s, ∀ x, 0 ≤ f v x) ∧
    ∀ x, G x = ((∏ v ∈ s, f v (p v x) : ℝ) : ℂ)}

theorem big_nonneg_products_one : (1 : C(A,ℂ)) ∈ bigNonnegProducts p := by
  exact ⟨∅,fun _ => 1,by simp,by simp⟩

theorem big_nonneg_products_mul {G H : C(A,ℂ)} (hG : G ∈ bigNonnegProducts p)
    (hH : H ∈ bigNonnegProducts p) : G * H ∈ bigNonnegProducts p := by
  classical
  obtain ⟨s,f,hf,hf'⟩ := hG
  obtain ⟨t,g,hg,hg'⟩ := hH
  let pad := fun (s : Finset ι) (f : ∀ v, C(Y v,ℝ)) (v : ι) =>
    if v ∈ s then f v else 1
  have hp (s : Finset ι) (f : ∀ v, C(Y v,ℝ)) (h : ∀ v ∈ s, ∀ x, 0 ≤ f v x)
      (v : ι) (y : Y v) : 0 ≤ pad s f v y := by
    by_cases hv : v ∈ s
    · simpa only [pad,if_pos hv] using h v hv y
    · simp [pad,hv]
  have he (s r : Finset ι) (hs : s ⊆ r) (f : ∀ v, C(Y v,ℝ)) (x : A) :
      (∏ v ∈ s, f v (p v x)) = ∏ v ∈ r, pad s f v (p v x) := by
    calc
      _ = ∏ v ∈ s, pad s f v (p v x) := Finset.prod_congr rfl fun v hv => by simp [pad,hv]
      _ = _ := Finset.prod_subset hs fun v _ hv => by simp [pad,hv]
  refine ⟨s ∪ t,fun v => pad s f v * pad t g v,fun v _ y => ?_,fun x => ?_⟩
  · exact mul_nonneg (hp s f hf v y) (hp t g hg v y)
  · simp only [ContinuousMap.mul_apply,hf',hg',Finset.prod_mul_distrib,Complex.ofReal_mul]
    rw [he s (s ∪ t) Finset.subset_union_left f x, he t (s ∪ t) Finset.subset_union_right g x]

theorem big_nonneg_products_star {G : C(A,ℂ)} (hG : G ∈ bigNonnegProducts p) :
    star G ∈ bigNonnegProducts p := by
  obtain ⟨s,f,hf,hg⟩ := hG
  exact ⟨s,f,hf,fun x => by rw [ContinuousMap.star_apply,hg]; simp⟩

noncomputable def bigNonnegAlgebra : StarSubalgebra ℂ C(A,ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (bigNonnegProducts p)
  star_mem' := by
    show Algebra.adjoin ℂ (bigNonnegProducts p) ≤ star (Algebra.adjoin ℂ (bigNonnegProducts p))
    exact Algebra.adjoin_le fun _ h => Algebra.subset_adjoin (big_nonneg_products_star p h)

theorem big_nonneg_algebra_span :
    (bigNonnegAlgebra p).toSubalgebra.toSubmodule = Submodule.span ℂ (bigNonnegProducts p) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Set.Subset.trans ?_ Submodule.subset_span
  intro G hG
  exact Submonoid.closure_induction (fun _ h => h) (big_nonneg_products_one p)
    (fun _ _ _ _ hf hg => big_nonneg_products_mul p hf hg) hG

variable [∀ v, CompactSpace (Y v)] [∀ v, T2Space (Y v)]
    (hp : ∀ x y, x ≠ y → ∃ v, p v x ≠ p v y)
include hp

theorem big_nonneg_separates_points : (bigNonnegAlgebra p).SeparatesPoints := by
  classical
  intro x y hxy
  obtain ⟨i, hi⟩ := hp x y hxy
  obtain ⟨g,hg₀,hg₁,hg⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
    isClosed_singleton (Set.disjoint_singleton.mpr hi)
  let f : C(Y i,ℂ) := ⟨fun z => (g z : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have hf : f.comp (p i) ∈ bigNonnegProducts p := by
    refine ⟨{i},Function.update (fun v => (1 : C(Y v,ℝ))) i g,?_,?_⟩
    · intro v hv z
      obtain rfl := Finset.mem_singleton.mp hv
      simpa only [Function.update_self] using (hg z).1
    · intro z
      simp [f]
  refine ⟨_,⟨f.comp (p i),Algebra.subset_adjoin hf,rfl⟩,?_⟩
  have hz : g (p i x) = 0 := hg₀ (Set.mem_singleton _)
  have ho : g (p i y) = 1 := hg₁ (Set.mem_singleton _)
  change (g (p i x) : ℂ) ≠ (g (p i y) : ℂ)
  simp [hz,ho]

theorem big_dense_nonneg_products [CompactSpace A] :
    Dense (Submodule.span ℂ (bigNonnegProducts p) : Set C(A,ℂ)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← big_nonneg_algebra_span p]
  exact congrArg (fun B : StarSubalgebra ℂ C(A,ℂ) => B.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      (big_nonneg_separates_points p hp))

end Manin
