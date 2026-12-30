import Manin.NormWindows
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! §8, Lemma 8.1. Group ideal coefficients by their positive integral
norms, for both real cutoff windows and unordered convergent series. -/

namespace Manin

open Filter Topology
open scoped NumberField nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] (q : (Ideal (𝓞 K))⁰)

/-- The finite family of ideals away from q of a given absolute norm. -/
noncomputable def normFiber (n : ℕ) : Finset (PrimeToIdeal q) :=
  (normWindow q n).filter fun I => Ideal.absNorm I.val = n

theorem mem_normFiber (n : ℕ) (I : PrimeToIdeal q) :
    I ∈ normFiber q n ↔ Ideal.absNorm I.val = n := by
  rw [normFiber, Finset.mem_filter, mem_normWindow]
  exact and_iff_right_of_imp fun h => by simp [idealNorm, h]

theorem normFiber_zero : normFiber q 0 = ∅ := by
  ext I
  simp [mem_normFiber, Ideal.absNorm_eq_zero_iff, I.property.1]

theorem pairwiseDisjoint_normFiber (s : Set ℕ) : s.PairwiseDisjoint (normFiber q) := by
  intro i _ j _ hij
  refine Finset.disjoint_left.mpr fun I hi hj => hij ?_
  exact ((mem_normFiber q i I).mp hi).symm.trans ((mem_normFiber q j I).mp hj)

variable {M : Type*} [AddCommMonoid M]

/-- The cutoff can be negative, in which case both sums are empty. -/
theorem sum_normWindow_eq_sum_normFiber (X : ℝ) (f : PrimeToIdeal q → M) :
    (∑ I ∈ normWindow q X, f I) =
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ∑ I ∈ normFiber q n, f I := by
  classical
  have he : normWindow q X = (Finset.Icc 1 ⌊X⌋₊).biUnion (normFiber q) := by
    ext I
    have hn : Ideal.absNorm I.val ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp I.property.1
    rw [mem_normWindow, Finset.mem_biUnion]
    constructor
    · intro hi
      exact ⟨Ideal.absNorm I.val, Finset.mem_Icc.mpr
        ⟨Nat.one_le_iff_ne_zero.mpr hn, Nat.le_floor hi⟩, (mem_normFiber q _ I).mpr rfl⟩
    · rintro ⟨n, h, hi⟩
      obtain rfl := (mem_normFiber q n I).mp hi
      exact (Nat.le_floor_iff' hn).mp (Finset.mem_Icc.mp h).2
  rw [he, Finset.sum_biUnion (pairwiseDisjoint_normFiber q _)]

/-- Taking unions of the fibers for finite sets of norms is cofinal among
all finite sets of ideals. No completeness or rearrangement hypothesis is needed. -/
theorem hasSum_normFiber [TopologicalSpace M] {f : PrimeToIdeal q → M} {a : M}
    (hf : HasSum f a) : HasSum (fun n => ∑ I ∈ normFiber q n, f I) a := by
  classical
  have ht : Tendsto (fun s : Finset ℕ => s.biUnion (normFiber q)) atTop atTop := by
    refine tendsto_atTop.2 fun T => eventually_atTop.2 ?_
    refine ⟨T.image (fun I => Ideal.absNorm I.val), fun s hs => ?_⟩
    intro I hi
    exact Finset.mem_biUnion.mpr ⟨Ideal.absNorm I.val, hs (Finset.mem_image_of_mem _ hi),
      (mem_normFiber q _ I).mpr rfl⟩
  unfold HasSum at hf ⊢
  exact (hf.comp ht).congr' (Eventually.of_forall fun s =>
    Finset.sum_biUnion (pairwiseDisjoint_normFiber q (s : Set ℕ)))

end Manin
