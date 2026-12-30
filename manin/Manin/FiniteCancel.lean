import Manin.AtomicInverse
import Manin.KernelCommute
import Manin.RegularKernel

/-! §3, Lemma 3.3, Step 2. Finite geometric cancellation of the regularizing
factors. The two products over places use the same order. -/

namespace Manin

open scoped BoundedContinuousFunction

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]

/-- Geometric inverses in increasing order, opposite to the local product. -/
noncomputable def localInverse (w : ℕ → W) (z : ℕ → ℂ) (m : ℕ) : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ)) :=
  regularProduct (fun i => atomicInverse (w i) (z i)) m

theorem localTheta_mul_localInverse (w : ℕ → W) {z : ℕ → ℂ} {m : ℕ}
    (hz : ∀ i < m, ‖z i‖ < 1) :
    localTheta (fun i => atomShift (w i) (z i)) m * localInverse w z m = 1 := by
  induction m with
  | zero => exact one_mul (1 : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ)))
  | succ m ih =>
    change ((1 - atomShift (w m) (z m)) * localTheta (fun i => atomShift (w i) (z i)) m) *
      (localInverse w z m * atomicInverse (w m) (z m)) = 1
    rw [mul_assoc, ← mul_assoc (localTheta _ _), ih (fun i hi => hz i (Nat.lt_succ_of_lt hi)),
      one_mul, one_sub_atomShift_mul_atomicInverse _ (hz m m.lt_succ_self)]

theorem localInverse_mul_localTheta (w : ℕ → W) {z : ℕ → ℂ} {m : ℕ}
    (hz : ∀ i < m, ‖z i‖ < 1) :
    localInverse w z m * localTheta (fun i => atomShift (w i) (z i)) m = 1 := by
  induction m with
  | zero => exact one_mul (1 : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ)))
  | succ m ih =>
    change (localInverse w z m * atomicInverse (w m) (z m)) *
      ((1 - atomShift (w m) (z m)) * localTheta (fun i => atomShift (w i) (z i)) m) = 1
    rw [mul_assoc, ← mul_assoc (atomicInverse _ _),
      atomicInverse_mul_one_sub_atomShift _ (hz m m.lt_succ_self), one_mul]
    exact ih fun i hi => hz i (Nat.lt_succ_of_lt hi)

variable [MeasurableAdd₂ W]

/-- Commutation follows from the two-sided inverse, without assuming
a kernel representation of the infinite geometric sum. -/
theorem commute_localInverse_of_hasKernel {A : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} (hA : HasKernel A)
    (w : ℕ → W) {z : ℕ → ℂ} {m : ℕ} (hz : ∀ i < m, ‖z i‖ < 1) :
    Commute A (localInverse w z m) := by
  let P := localTheta (fun i => atomShift (w i) (z i)) m
  let Q := localInverse w z m
  have hP : HasKernel P := hasKernel_theta fun i _ => hasKernel_atomShift (w i) (z i)
  have hPQ : P * Q = 1 := localTheta_mul_localInverse w hz
  have hQP : Q * P = 1 := localInverse_mul_localTheta w hz
  change A * Q = Q * A
  calc
    A * Q = (Q * P) * (A * Q) := by rw [hQP, one_mul]
    _ = Q * (A * (P * Q)) := by
      rw [mul_assoc Q P, ← mul_assoc P A, ← (commute_of_hasKernel hA hP).eq, mul_assoc A P]
    _ = Q * A := by rw [hPQ, mul_one]

/-- Finite-place identity before passing to the regularized limit. -/
theorem regularProduct_cancel_localInverse {A : ℕ → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} {m : ℕ → ℕ}
    (w : ℕ → ℕ → W) {z : ℕ → ℕ → ℂ} (hA : ∀ v, HasKernel (A v))
    (hz : ∀ v, ∀ i < m v, ‖z v i‖ < 1) (n : ℕ) :
    regularProduct (fun v => A v * localTheta (fun i => atomShift (w v i) (z v i)) (m v)) n *
      regularProduct (fun v => localInverse (w v) (z v) (m v)) n = regularProduct A n := by
  let P := fun v => localTheta (fun i => atomShift (w v i) (z v i)) (m v)
  let X := fun v => A v * P v
  let Y := fun v => localInverse (w v) (z v) (m v)
  have hX (v) : HasKernel (X v) := hasKernel_comp (hA v)
    (hasKernel_theta fun i _ => hasKernel_atomShift (w v i) (z v i))
  have hcomm (v k) : Commute (X v) (regularProduct Y k) := by
    induction k with
    | zero => exact Commute.one_right (X v)
    | succ k ih => exact ih.mul_right (commute_localInverse_of_hasKernel (hX v) (w k) (hz k))
  have hXY (v) : X v * Y v = A v := by
    have hPY : P v * Y v = 1 := localTheta_mul_localInverse (w v) (hz v)
    change A v * P v * Y v = A v
    rw [mul_assoc, hPY, mul_one]
  change regularProduct X n * regularProduct Y n = regularProduct A n
  induction n with
  | zero => exact one_mul (1 : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ)))
  | succ n ih =>
    change (regularProduct X n * X n) * (regularProduct Y n * Y n) = regularProduct A n * A n
    rw [mul_assoc, ← mul_assoc (X n), (hcomm n n).eq, mul_assoc (regularProduct Y n),
      hXY n, ← mul_assoc, ih]

end Manin
