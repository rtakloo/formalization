import Manin.ProductApprox
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! §4, (4.8). Approximation by separated tests with a real cutoff.
All approximants have the same support bounds, independent of the tolerance. -/

namespace Manin

open Set

variable {A V : Type*} [TopologicalSpace A] [CompactSpace A] [T2Space A]
  [TopologicalSpace V]

/-- Interpolate the last variable by a real partition of unity on the
closed set L. Its total weight is at most one off L, where F vanishes. -/
theorem exists_triple_approximation {F : A × V × ℝ → ℂ} {K : Set V} {L : Set ℝ}
    (hF : Continuous F) (hK : IsCompact K) (hL : IsCompact L)
    (hs : ∀ a v z, (v,z) ∉ K ×ˢ L → F (a,v,z) = 0) :
    ∃ L' : Set ℝ, IsCompact L' ∧ L ⊆ L' ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (φ : Fin n → A → ℂ) (ψ : Fin n → V → ℂ) (q : Fin n → ℝ → ℝ),
        (∀ i, Continuous (φ i)) ∧ (∀ i, Continuous (ψ i)) ∧ (∀ i, Continuous (q i)) ∧
        (∀ i v, v ∉ K → ψ i v = 0) ∧ (∀ i z, z ∉ L' → q i z = 0) ∧
        ∀ a v z, ‖F (a,v,z) - ∑ i, φ i a * ψ i v * (q i z : ℂ)‖ ≤ ε := by
  classical
  obtain ⟨L', hL', hsub⟩ := exists_compact_superset hL
  refine ⟨L', hL', hsub.trans interior_subset, fun ε hε => ?_⟩
  have hp : 0 < ε / 2 := half_pos hε
  have hlocal (z : ℝ) : ∃ U : Set ℝ, IsOpen U ∧ z ∈ U ∧
      ∀ w ∈ U, ∀ a v, ‖F (a,v,w) - F (a,v,z)‖ ≤ ε / 2 := by
    let O := {p : ℝ × A × V | ‖F (p.2.1,p.2.2,p.1) - F (p.2.1,p.2.2,z)‖ < ε / 2}
    have ho : IsOpen O := isOpen_lt
      ((hF.comp ((continuous_snd.fst).prodMk (continuous_snd.snd.prodMk continuous_fst))).sub
        (hF.comp ((continuous_snd.fst).prodMk (continuous_snd.snd.prodMk continuous_const)))).norm
      continuous_const
    have hsubO : ({z} : Set ℝ) ×ˢ ((univ : Set A) ×ˢ K) ⊆ O := by
      rintro ⟨w,a,v⟩ ⟨(rfl : w = z), _⟩
      simpa [O] using hp
    obtain ⟨U, T, hU, _, hz, hT, hot⟩ :=
      generalized_tube_lemma isCompact_singleton (isCompact_univ.prod hK) ho hsubO
    refine ⟨U, hU, singleton_subset_iff.mp hz, fun w hw a v => ?_⟩
    by_cases hv : v ∈ K
    · have hmem : (w,a,v) ∈ O := hot ⟨hw, hT ⟨mem_univ a, hv⟩⟩
      exact le_of_lt hmem
    · have hzv (u : ℝ) : F (a,v,u) = 0 := hs a v u fun hm => hv hm.1
      simpa [hzv] using hp.le
  choose U hU hz hclose using hlocal
  obtain ⟨t, ht⟩ := hL.elim_finite_subcover U hU
    (fun z _ => mem_iUnion.mpr ⟨z, hz z⟩)
  have cover : L ⊆ ⋃ i : ↥t, U i ∩ interior L' := by
    intro z h
    obtain ⟨i,hi,hiz⟩ := mem_iUnion₂.mp (ht h)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩, hiz, hsub h⟩
  obtain ⟨q, hq⟩ := PartitionOfUnity.exists_isSubordinate hL.isClosed
    (fun i : ↥t => U i ∩ interior L') (fun i => (hU _).inter isOpen_interior) cover
  have hsample (i : ↥t) := exists_product_approximation
    (F := fun p : A × V => F (p.1,p.2,i))
    (by fun_prop) hK (fun a v hv => hs a v i fun h => hv h.1) _ hp
  choose n φ ψ hφ hψ hψs he using hsample
  let e := Fintype.equivFin (Σ i : ↥t, Fin (n i))
  let P (j : Σ i : ↥t, Fin (n i)) := φ j.1 j.2
  let R (j : Σ i : ↥t, Fin (n i)) := ψ j.1 j.2
  refine ⟨_, fun j => P (e.symm j), fun j => R (e.symm j),
    fun j => q (e.symm j).1, fun j => hφ _ _, fun j => hψ _ _, fun j => (q _).continuous,
    fun j => hψs _ _, ?_, ?_⟩
  · intro j z h
    by_contra hn
    exact h (interior_subset (hq (e.symm j).1 (subset_closure hn)).2)
  intro a v z
  rw [← e.sum_comp, Fintype.sum_sigma]
  simp only [Equiv.symm_apply_apply, ← Finset.sum_mul, P, R]
  let S (i : ↥t) := ∑ j, φ i j a * ψ i j v
  have hmass : F (a,v,z) * (∑ i, (q i z : ℂ)) = F (a,v,z) := by
    by_cases h : z ∈ L
    · have hone : ∑ i, q i z = 1 := by
        simpa only [finsum_eq_sum_of_fintype] using q.sum_eq_one h
      rw [← Complex.ofReal_sum, hone, Complex.ofReal_one, mul_one]
    · rw [hs a v z (fun h' => h h'.2), zero_mul]
  calc
    _ = ‖∑ i, (F (a,v,z) - S i) * (q i z : ℂ)‖ := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hmass, S]
    _ ≤ ∑ i, ‖(F (a,v,z) - S i) * (q i z : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ε * q i z := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : q i z = 0
      · simp [hi]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (q.nonneg i z)]
      apply mul_le_mul_of_nonneg_right _ (q.nonneg i z)
      calc
        _ ≤ ‖F (a,v,z) - F (a,v,i)‖ + ‖F (a,v,i) - S i‖ := by
          simpa only [dist_eq_norm] using dist_triangle (F (a,v,z)) (F (a,v,i)) (S i)
        _ ≤ ε / 2 + ε / 2 :=
          add_le_add (hclose _ _ (hq i (subset_closure hi)).1 a v) (he i a v)
        _ = ε := add_halves ε
    _ ≤ ε := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right hε.le (by
        simpa only [finsum_eq_sum_of_fintype] using q.sum_le_one z)

end Manin
