import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Field

/-! Lemma 9.1. A common nonzero leading form cannot occur with
different pole orders. Scaling a normal vector by one half multiplies
a homogeneous term of degree −m by 2^m. -/

namespace Manin

variable {U K : Type*} [Field K] [CharZero K]

theorem relative_degree_unique {m n : ℕ} {F G H : U → K} {a b : K} (half : U → U)
    (hF : ∃ u, F u ≠ 0) (hG : ∃ u, G u ≠ 0)
    (hf : ∀ u, F u = a * H u) (hg : ∀ u, G u = b * H u)
    (hm : ∀ u, F (half u) = (2 : K)^m * F u)
    (hn : ∀ u, G (half u) = (2 : K)^n * G u) : m = n := by
  obtain ⟨u,hu⟩ := hF
  obtain ⟨v,hv⟩ := hG
  have hb : b ≠ 0 := by
    intro he
    exact hv (by rw [hg,he,zero_mul])
  have hH (x : U) : H (half x) = (2 : K)^n * H x := by
    apply mul_left_cancel₀ hb
    rw [← hg,hn,hg,mul_left_comm]
  have hp : (2 : K)^m = (2 : K)^n := by
    apply mul_right_cancel₀ hu
    rw [← hm,hf,hH,hf,mul_left_comm]
  apply Nat.pow_right_injective (show 2 ≤ (2 : ℕ) from le_rfl)
  apply Nat.cast_injective (R := K)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hp

end Manin
