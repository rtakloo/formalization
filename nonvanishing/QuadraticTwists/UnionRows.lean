import QuadraticTwists.UnionMoments

/-! # A common prime set and a common law for all entries of a fixed list -/
noncomputable section
namespace QuadraticTwists.Arithmetic.FixedList
open Sieve Transfer TraceError Instance Finset Filter Topology Real Moments
open scoped Classical

structure Series (X : ℕ → Population) (ι : Type) where
  D : ι → Twist
  distinct : Function.Injective (fun i => (D i).value)
  admissible : ∀ i k, sign (X k) (D i) = 1
  values : ∀ i k, Continued (X k) (D i)

variable {X : ℕ → Population} {ι : Type}

def Series.atIndex (U : Series X ι) (i : ι) (k : ℕ) : Instance :=
  ⟨X k,U.D i,U.values i k⟩

def Series.pair (U : Series X ι) (i l : ι) (h : i ≠ l) (k : ℕ) : Pair :=
  ⟨X k,U.D i,U.D l,fun e => h (U.distinct e),U.admissible i k,U.admissible l k,
    U.values i k,U.values l k⟩

def weights (X : ℕ → Population) (μ : ∀ k, Law (X k).d) : Family where
  size k := (X k).d
  w k := (μ k).w
  nonneg k := (μ k).nonneg

theorem unit_mass (μ : ∀ k, Law (X k).d) (k : ℕ) : (weights X μ).total k = 1 := by
  simpa only [Family.total,Family.mean,weights,mul_one] using (μ k).total

def Series.success (U : Series X ι) (h : ℕ → ℝ) (i : ι) (k : ℕ) (t : Fin (X k).d) :=
  (U.atIndex i k).scale (h k) ≤ ‖(U.values i k).central t‖

def length (X : ℕ → Population) (k : ℕ) := 2*((X k).halfWeight:ℝ)

def clipped (T : Inputs X) (j k : ℕ) := tilted (X k) j (T.pos k)

theorem event_leakage (μ : ∀ k, Law (X k).d) (A B : (weights X μ).Event)
    (V : (weights X μ).Stat) (hs : ∀ k, A k ⊆ B k)
    (ht : Tendsto ((weights X μ).leakage A (fun k t => |V k t|)) atTop (𝓝 0)) :
    Tendsto ((weights X μ).leakage B V) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (Eventually.of_forall fun k => ?_) ht
  rw [Real.norm_eq_abs,Family.leakage,Family.leakage,Family.mean,Family.mean]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  rw [abs_mul,abs_of_nonneg ((weights X μ).nonneg k t)]
  apply mul_le_mul_of_nonneg_left _ ((weights X μ).nonneg k t)
  by_cases h : t ∈ A k
  · simp [h,hs k h]
  · simp only [if_neg h]
    split <;> simp

variable {n : ℕ} (U : Series X (Fin n))

def shared (j : ℕ) := places j ∪ univ.biUnion (fun i => (U.D i).q.primeFactors)

theorem shared_prime (j : ℕ) : ∀ p ∈ shared U j, Nat.Prime p := by
  intro p h
  rcases mem_union.mp h with h|h
  · exact places_prime j p h
  obtain ⟨_,_,ht⟩ := mem_biUnion.mp h
  exact Nat.prime_of_mem_primeFactors ht

theorem shared_eq (j : ℕ) (i : Fin n) (k : ℕ) :
    forbidden (U.atIndex i k) (shared U j) = shared U j := by
  rw [forbidden_eq]
  exact union_eq_left.mpr fun p h => mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)

def hit (h : ℕ → ℝ) (k : ℕ) : Set (Fin (X k).d) :=
  {t | ∃ i, U.success h i k t}

theorem clipped_list (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (d : MixedInput.AdditiveDavenport) (T : Inputs X) (D : Ramanujan)
    (hw : Tendsto (length X) atTop atTop) (h : ℕ → ℝ) (hh : Tendsto h atTop atTop)
    {j : ℕ} (hj : 0 < j) :
    Lower ((weights X (clipped T j)).mass (hit U h)) ((n:ℝ)/(n+3)) := by
  let P := shared U j
  let μ := clipped T j
  have hp := shared_prime U j
  have hsub : places j ⊆ P := subset_union_left
  apply Family.fixed_list_of_pairs _ _ n
  intro a ha ha'
  let V : Fin n → (weights X μ).Stat := fun i k => (box (U.atIndex i k) P a).value
  have ht (i : Fin n) := single_row (U.atIndex i) E H F T D hw (fun _ => rfl)
    (U.admissible i) hj P hp hsub ha ha' h hh
  refine ⟨V,fun i => (ht i).1,?_,?_⟩
  · intro i
    exact event_leakage μ (fun k => {t | U.success h i k t}) (hit U h) (V i)
      (fun k _ ht => ⟨i,ht⟩) (ht i).2.2
  · intro i l
    by_cases he : i = l
    · subst l
      rw [if_pos rfl]
      simp only [← sq]
      exact (ht i).2.1
    rw [if_neg he,add_zero]
    exact cross (U.pair i l he) E H F d T D hw (fun _ => rfl) (fun _ => rfl)
      hj P hp hsub (shared_eq U j i) (shared_eq U j l) ha ha'

end QuadraticTwists.Arithmetic.FixedList
