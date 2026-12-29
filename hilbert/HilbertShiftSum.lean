import HilbertBoxes
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Basic

/-! §27. Average finite shifts on any additive lattice. Translation
of the enlarged box back to the original support is exact. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Boxes
open Finset
open scoped Classical ComplexConjugate
variable {L P : Type} [AddCommGroup L] [AddCommGroup P]

theorem move_sum (B T : Finset P) (b : P) (f : P → ℂ)
    (h : ∀ z ∈ T, z-b ∈ B) (hs : ∀ z, z ∉ T → f z = 0) :
    ∑ z ∈ B, f (z+b) = ∑ z ∈ T, f z := by
  rw [← sum_image (g := fun z => z+b) (f := f)
    (fun _ _ _ _ he => add_right_cancel he)]
  exact (sum_subset (fun z hz => mem_image.mpr ⟨z-b,h z hz,sub_add_cancel _ _⟩)
    (fun z _ hn => hs z hn)).symm

def corr (T : Finset P) (f : P → ℂ) (w : P → ℝ) (h : P) :=
  ∑ z ∈ T, (w z:ℂ) * (f (z+h) * conj (f z))

theorem shift_square (B T : Finset P) (S : Finset L) (σ : L →+ P)
    (f : P → ℂ) (w : P → ℝ)
    (h : ∀ b ∈ S, ∀ z ∈ T, z-σ b ∈ B) (hs : ∀ z, z ∉ T → f z = 0)
    (hw : ∀ b ∈ S, ∀ z, w (z+σ b) = w z) :
    (↑(∑ z ∈ B, w z * ‖∑ a ∈ S, f (z+σ a)‖^2):ℂ) =
      ∑ b ∈ S, ∑ a ∈ S, corr T f w (σ (a-b)) := by
  have step (b) (hb : b ∈ S) (a : L) :
      corr T f w (σ (a-b)) =
      ∑ z ∈ B, (w z:ℂ)*(f (z+σ a)*conj (f (z+σ b))) := by
    unfold corr
    rw [← move_sum B T (σ b) _ (h b hb) (by intro z hz; simp [hs z hz])]
    simp only [hw b hb,map_sub,add_assoc,add_sub_cancel]
  rw [sum_congr rfl (fun b hb => sum_congr rfl (fun a _ => step b hb a))]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
    ← Complex.mul_conj',map_sum,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]

end QuadraticTwists.Hilbert.Boxes
