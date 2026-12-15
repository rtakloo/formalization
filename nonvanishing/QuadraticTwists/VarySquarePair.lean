import QuadraticTwists.VarySquare
import QuadraticTwists.VaryRows

/-! # Simultaneous linear and square moments at the common unramified rows. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VarySquare
open Sieve Real Filter Topology Finset TraceError PrimeMoment ShortGaussian Gaussian LogTilt VaryRows

variable (U : ℕ → Pair) (P : Finset ℕ) {a : ℝ}

theorem short_trim
    (hw : Tendsto (fun k => K (first (U k))) atTop atTop) (ha : 0 < a) :
    ∀ᶠ k in atTop, trim (U k) P ⊆ shortSet (Joint.left U) P a k ∧
      trim (U k) P ⊆ shortSet (Joint.right U) P a k := by
  filter_upwards [LinearGaussian.short_lengths (Joint.left U) hw ha 0] with k hk
  have h (p : ℕ) (hp : p ∈ trim (U k) P) :
      p ∈ shortSet (Joint.left U) P a k ∧ p ∈ shortSet (Joint.right U) P a k := by
    obtain ⟨hp,hq⟩ := mem_sdiff.mp hp
    rw [Nat.primeFactors_mul (U k).D₁.positive.ne' (U k).D₂.positive.ne',mem_union] at hq
    obtain ⟨hpr,hp⟩ := mem_sdiff.mp hp
    obtain ⟨hb,hpr⟩ := mem_filter.mp hpr
    have hy : (p:ℝ) ≤ Y (K (first (U k))) :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hb))).trans
        (Nat.floor_le (by exact (zero_le_one.trans hk.1)))
    have hm := Typical.ProductRule.prime_mem hpr (hy.trans hk.2.1)
    constructor
    · refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hm,?_⟩,hy⟩
      rw [forbidden_eq,mem_union]
      exact fun h => h.elim hp fun hh => hq (.inl hh)
    · refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hm,?_⟩,hy⟩
      rw [forbidden_eq,mem_union]
      exact fun h => h.elim hp fun hh => hq (.inr hh)
  exact ⟨fun p hp => (h p hp).1,fun p hp => (h p hp).2⟩

theorem pair_tests (E : PrimeEstimates) (H : SquareTrace.External) (F : Active.Fourier)
    (hp : ∀ p ∈ P, Nat.Prime p) (ha : 0 < a) (ha' : a < 1/3)
    (hw : Tendsto (fun k => K (first (U k))) atTop atTop)
    (hi : Tendsto (fun k => log ((U k).D₁.q:ℝ) / log (K (first (U k)))) atTop (𝓝 0))
    (hj : Tendsto (fun k => log ((U k).D₂.q:ℝ) / log (K (first (U k)))) atTop (𝓝 0))
    (hr : WickRows (Joint.left U) P (fun k => trim (U k) P)
      (fun k => ShortGaussian.coeff (U k).D₁ (K (first (U k))))
      (fun k => ShortGaussian.coeff (U k).D₂ (K (first (U k))))) :
    let T := fun k => trim (U k) P
    let x := fun k => ShortGaussian.coeff (U k).D₁ (K (first (U k)))
    let y := fun k => ShortGaussian.coeff (U k).D₂ (K (first (U k)))
    (LinearTests (Joint.left U) P T x y a ∧ SquareTests (Joint.left U) P T x y a) ∧
    (LinearTests (Joint.right U) P T x y a ∧ SquareTests (Joint.right U) P T x y a) := by
  intro T x y
  have hb : RowBound x y := by
    filter_upwards [hw.eventually (B_top.eventually (eventually_ge_atTop 1))] with k hk p
    have h (D : Twist) : |ShortGaussian.coeff D (K (first (U k))) p| ≤ 1/√(p:ℝ) :=
      (scale_bound D _ p).trans (div_le_self (by positivity) (one_le_sqrt.mpr hk))
    exact ⟨h _,h _⟩
  have hv : ReturnLimit T x y := fun i j =>
    wick_limit hr.toDiffuse hr.self₁ hr.self₂ hr.cross i j
  have ht := short_trim U P hw ha
  exact ⟨tests (Joint.left U) P E H F hp ha ha' hw
    (Eventually.of_forall fun k => (U k).admissible₁) hi (ht.mono fun _ h => h.1) hb hv,
    tests (Joint.right U) P E H F hp ha ha' hw
    (Eventually.of_forall fun k => (U k).admissible₂) hj (ht.mono fun _ h => h.2) hb hv⟩

end QuadraticTwists.Arithmetic.Joint.VarySquare
