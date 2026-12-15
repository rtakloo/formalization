import QuadraticTwists.VaryLinear

/-! # Restricting both short rows to a common subset in §20.3. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VarySquare
open Sieve Real Filter Topology Finset TraceError PrimeMoment ShortGaussian Gaussian LogTilt

def mask (T : ℕ → Finset ℕ) (x : ℕ → ℕ → ℝ) (k p : ℕ) :=
  if p ∈ T k then x k p else 0

variable {T : ℕ → Finset ℕ} {x y : ℕ → ℕ → ℝ} {k : ℕ} {S : Finset ℕ}

theorem mask_bound (T : ℕ → Finset ℕ) (h : RowBound x y) :
    RowBound (mask T x) (mask T y) := by
  filter_upwards [h] with k hk p
  by_cases hp : p ∈ T k
  · simpa [mask,hp] using hk p
  · simp [mask,hp]

theorem mask_sum (h : T k ⊆ S) (x : ℕ → ℕ → ℝ) (f : ℕ → ℝ) :
    ∑ p ∈ S, mask T x k p * f p = ∑ p ∈ T k, x k p * f p := by
  rw [← sum_subset h (f := fun p => mask T x k p * f p) (fun p _ hp => by simp [mask,hp])]
  exact sum_congr rfl fun p hp => by simp [mask,hp]

theorem mask_step (h : T k ⊆ S) (x : ℕ → ℕ → ℝ) (f : ℕ → ℝ) :
    step S (mask T x k) f = step (T k) (x k) f := by
  funext n
  unfold step
  exact mask_sum h x _

theorem mask_mixed (h : T k ⊆ S) (x y : ℕ → ℕ → ℝ) (i j : ℕ) :
    mixed S (mask T x k) (mask T y k) i j = mixed (T k) (x k) (y k) i j := by
  induction i with
  | zero =>
    rw [mixed,mixed]
    induction j with
    | zero => funext n; simp [walk]
    | succ j ih =>
      funext n
      rw [walk,walk,ih,mask_step h]
  | succ i ih => rw [mixed,mixed,ih,mask_step h]

theorem mask_return {U : ℕ → Finset ℕ} (h : ∀ᶠ k in atTop, T k ⊆ U k)
    (hr : ReturnLimit T x y) : ReturnLimit U (mask T x) (mask T y) := by
  intro i j
  apply (hr i j).congr'
  filter_upwards [h] with k hk
  rw [mask_mixed hk]

theorem mask_monomial (J : ℕ → Instance) {U : ℕ → Finset ℕ} (h : T k ⊆ U k)
    (x y : ℕ → ℕ → ℝ) (i j : ℕ) (t : Fin (J k).F.d) :
    monomial J U (mask T x) (mask T y) i j k t = monomial J T x y i j k t := by
  unfold monomial poly
  rw [mask_sum h,mask_sum h]

end QuadraticTwists.Arithmetic.Joint.VarySquare
