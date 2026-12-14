import QuadraticTwists.MixedKernel
import QuadraticTwists.MixedEntry

/-! # The two transformed mollifiers in the mixed main term of §12

Act on both variables of the signed kernel by the squarefree coefficient
transform. The resulting two-variable weight is multiplicative with
local entries F(1,1), F(1,p), F(p,1) and F(p,p).
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Squarefree HarmonicBox Finset MixedKernel

theorem cross_local {p : ℝ} (hp : 1 < p) (e : ℝ) :
    join (transpose (inv p)) (join (signedBlock p e) (inv p)) = MixedSeries.entry p e := by
  have h : p ≠ 0 := by linarith
  have k : p-1 ≠ 0 := by linarith
  funext a b
  cases a <;> cases b <;>
    simp [join,Fintype.sum_bool,transpose,inv,signedBlock,MixedSeries.entry] <;>
    field_simp <;> ring

/-- The two cutoffs can be chosen independently. The block calculation
works for any real parameters e on the common support. -/
theorem cross_transform {ι : Type} [Fintype ι] [DecidableEq ι]
    (p e : ι → ℝ) (hp : ∀ j, 1 < p j) (u v : Divisor ι → ℝ) :
    (∑ m, ∑ n, Squarefree.coeff p u m * Squarefree.coeff p v n *
      ∏ j, signedBlock (p j) (e j) (m j) (n j)) =
    ∑ m, ∑ n, u m * v n * ∏ j, MixedSeries.entry (p j) (e j) (m j) (n j) := by
  have h := Squarefree.congruence (fun j => signedBlock (p j) (e j))
    (fun j => inv (p j)) u v
  simp_rw [cross_local (hp _) (e _)] at h
  exact h

theorem cross_profile (A : Box) (X Y : Twist)
    (hx : ∀ j : A.Place, alpha X j.val ^ 2 = 1 / A.p j)
    (hy : ∀ j : A.Place, alpha Y j.val ^ 2 = 1 / A.p j) :
    (∑ m, ∑ n, sharp A.p A.X m * sharp A.p A.X n *
      (alpha X (ix A m) * alpha Y (ix A n) *
        ∑ b ∈ (Nat.gcd (ix A m) (ix A n)).divisors,
          crossCoeff X Y (ix A m / b * (ix A n / b)))) =
    ∑ m, ∑ n, cut A.p A.X m * cut A.p A.X n *
      ∏ j : A.Place, MixedSeries.entry (A.p j) (A.p j * (alpha X j.val * alpha Y j.val))
        (m j) (n j) := by
  simp_rw [cross_kernel A X Y hx hy]
  exact cross_transform A.p (fun j => A.p j * (alpha X j.val * alpha Y j.val))
    A.prime_gt (cut A.p A.X) (cut A.p A.X)

end QuadraticTwists.Arithmetic.Sieve
