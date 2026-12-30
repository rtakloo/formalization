import Mathlib.Topology.PartitionOfUnity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.BigOperators

/-! §4, p. 30 of arXiv:2612.37749v1. Product approximation for the
change of metrics with one fixed compact set in the height space. -/

namespace Manin

open Set

variable {A V : Type*} [TopologicalSpace A] [CompactSpace A] [T2Space A]
  [TopologicalSpace V]

/-- Interpolate the slices of F by a partition of unity on A. Each
height test uses the same compact set K, independently of the tolerance. -/
theorem exists_product_approximation {F : A × V → ℂ} {K : Set V}
    (hF : Continuous F) (hK : IsCompact K) (hs : ∀ a v, v ∉ K → F (a,v) = 0) :
    ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (φ : Fin n → A → ℂ) (ψ : Fin n → V → ℂ),
        (∀ i, Continuous (φ i)) ∧ (∀ i, Continuous (ψ i)) ∧
        (∀ i v, v ∉ K → ψ i v = 0) ∧
        ∀ a v, ‖F (a,v) - ∑ i, φ i a * ψ i v‖ ≤ ε := by
  classical
  intro ε hε
  have hlocal (a : A) : ∃ U : Set A, IsOpen U ∧ a ∈ U ∧
      ∀ b ∈ U, ∀ v, ‖F (b,v) - F (a,v)‖ ≤ ε := by
    let O := {p : A × V | ‖F p - F (a,p.2)‖ < ε}
    have ho : IsOpen O :=
      isOpen_lt (hF.sub (hF.comp (continuous_const.prodMk continuous_snd))).norm continuous_const
    have hsub : ({a} : Set A) ×ˢ K ⊆ O := by
      rintro ⟨b,v⟩ ⟨(rfl : b = a), _⟩
      simpa [O] using hε
    obtain ⟨U, T, hU, _, ha, hT, hot⟩ :=
      generalized_tube_lemma isCompact_singleton hK ho hsub
    refine ⟨U, hU, singleton_subset_iff.mp ha, ?_⟩
    intro b hb v
    by_cases hv : v ∈ K
    · exact le_of_lt (hot (mk_mem_prod hb (hT hv)))
    · simpa [hs b v hv, hs a v hv] using hε.le
  choose U hU ha hclose using hlocal
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun a _ => mem_iUnion.mpr ⟨a, ha a⟩)
  let e := Fintype.equivFin (↥t)
  let x : Fin (Fintype.card (↥t)) → A := fun i => (e.symm i).val
  have cover : (univ : Set A) ⊆ ⋃ i, U (x i) := by
    intro a h
    obtain ⟨b,hb,hb'⟩ := mem_iUnion₂.mp (ht h)
    exact mem_iUnion.mpr ⟨e ⟨b,hb⟩, by simpa [x] using hb'⟩
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i => U (x i)) (fun i => hU _) cover
  refine ⟨_, fun i a => (f i a : ℂ), fun i v => F (x i,v),
    fun i => Complex.continuous_ofReal.comp (f i).continuous,
    fun i => hF.comp (continuous_const.prodMk continuous_id),
    fun i v hv => hs (x i) v hv, ?_⟩
  intro a v
  have hsum : ∑ i, f i a = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one (mem_univ a)
  have hsumC : ∑ i, (f i a : ℂ) = 1 := by rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one]
  calc
    _ = ‖∑ i, (f i a : ℂ) * (F (a,v) - F (x i,v))‖ := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumC, one_mul]
    _ ≤ ∑ i, ‖(f i a : ℂ) * (F (a,v) - F (x i,v))‖ := norm_sum_le _ _
    _ ≤ ∑ i, f i a * ε := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : f i a = 0
      · simp [hi]
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (f.nonneg i a)]
        exact mul_le_mul_of_nonneg_left (hclose _ _ (hf i (subset_closure hi)) v)
          (f.nonneg i a)
    _ = ε := by rw [← Finset.sum_mul, hsum, one_mul]

end Manin
