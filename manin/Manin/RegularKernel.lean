import Manin.KernelAlgebra
import Manin.RegularApplication

/-! §3, Lemma 3.3, Step 2. Finite products of local factors and their
corrections represent genuine weighted measures. -/

namespace Manin

open Filter Topology
open scoped BoundedContinuousFunction

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]

theorem hasKernel_sub {A B : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} (hA : HasKernel A) (hB : HasKernel B) :
    HasKernel (A - B) := by
  have he : (-1 : ℂ) • B = -B := by
    ext F w
    change (-1 : ℂ) * B F w = -B F w
    ring
  rw [sub_eq_add_neg, ← he]
  exact hasKernel_add hA (hasKernel_smul _ hB)

variable [MeasurableAdd₂ W]

theorem hasKernel_theta {T : ℕ → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} {m : ℕ}
    (hT : ∀ i < m, HasKernel (T i)) : HasKernel (localTheta T m) := by
  induction m with
  | zero => exact hasKernel_id W
  | succ m ih =>
    rw [localTheta]
    exact hasKernel_comp
      (hasKernel_sub (hasKernel_id W) (hT m m.lt_succ_self))
      (ih fun i hi => hT i (Nat.lt_succ_of_lt hi))

theorem hasKernel_regularProduct {A : ℕ → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} (hA : ∀ i, HasKernel (A i)) (n : ℕ) :
    HasKernel (regularProduct A n) := by
  induction n with
  | zero => exact hasKernel_id W
  | succ n ih => exact hasKernel_comp ih (hA n)

end Manin
