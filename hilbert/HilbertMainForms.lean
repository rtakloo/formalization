import QuadraticTwists.TraceForms
import HilbertIdealMoments

/-! §28. Sharp moment identities for arbitrary finite spectral weights.
Use the public sharp tensor contractions, retaining both local constants. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Real QuadraticTwists.Squarefree
variable {P ι : Type} [Fintype P] [DecidableEq P]
variable (p : P → ℝ) (X : ℝ) (s : Finset ι) (v : ι → ℝ) (f : Divisor P → ι → ℝ)

def sharpMix (i : ι) := ∑ m, sharp p X m * f m i

def secondEntry (K κ B C : ℝ) (m l : Divisor P) :=
  2*κ*(B*Squarefree.kernel p (log K) m l + C*tensor (fun i => A (p i)) m l)

theorem contract_second (hp : ∀ i, 1 < p i) (K κ B C : ℝ) :
    (∑ m, ∑ l, sharp p X m * sharp p X l * secondEntry p K κ B C m l) =
    2*κ*(B*(log K * H p (cut p X) + logTerm p X) + C*H p (cut p X)) := by
  have ho : form (fun i => A (p i)) (sharp p X) (sharp p X) = _ := sharp_ordinary p hp X
  unfold form at ho
  rw [← quadratic p hp X (log K),← ho]
  simp only [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold secondEntry; ring

theorem sharp_first (hp : ∀ i, 1 < p i) (B : ℝ) :
    (∑ i ∈ s, v i * sharpMix p X f i) - B*H p (cut p X) =
    ∑ m, sharp p X m * ((∑ i ∈ s, v i*f m i) - B / index p m) := by
  rw [← first p hp (cut p X)]
  simp only [sharpMix,sharp,mul_sub,mul_sum,sum_sub_distrib]
  rw [sum_comm]
  congr 1
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · exact sum_congr rfl fun _ _ => by ring

theorem sharp_second (hp : ∀ i, 1 < p i) (K κ B C : ℝ) :
    (∑ i ∈ s, v i * sharpMix p X f i ^ 2) -
    2*κ*(B*(log K * H p (cut p X) + logTerm p X) + C*H p (cut p X)) =
    ∑ m, ∑ l, sharp p X m * sharp p X l *
      ((∑ i ∈ s, v i * (f m i * f l i)) - secondEntry p K κ B C m l) := by
  rw [← contract_second p X hp K κ B C]
  simp only [sharpMix,sq,mul_sub,sum_sub_distrib,sum_mul,mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end QuadraticTwists.Hilbert.Hecke
