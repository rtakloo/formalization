import QuadraticTwists.ZPolynomialMoments

noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve Filter Topology Finset Real Squarefree Typical HarmonicBox
open scoped Classical ContDiff

variable (B : Box)

theorem cut_flipSet_past {a : ℝ} {g : ℝ → ℝ} (hg : ∀ x, a < x → g x = 0)
    (hX : log B.X = a * T B.J) (hX0 : 0 < B.X) (S : Finset B.Place)
    {c : Divisor B.Place} (hc : ∀ j ∈ S, c j = false) :
    Squarefree.cut B.p B.X (flipSet B S c) *
        g ((∑ j ∈ S, coordLog B.J j.val) + log (index B.p c) / T B.J)
      = Squarefree.cut B.p B.X c *
        g ((∑ j ∈ S, coordLog B.J j.val) + log (index B.p c) / T B.J) := by
  have hT := T_positive B.J
  by_cases hle : index B.p (flipSet B S c) ≤ B.X
  · have hc' : index B.p c ≤ B.X := by
      refine le_trans ?_ hle
      rw [index_flipSet B S hc]
      nlinarith [one_le_prod_places B S, index_pos B c]
    simp only [Squarefree.cut, if_pos hle, if_pos hc']
  · have hgt : a < log (index B.p (flipSet B S c)) / T B.J := by
      rw [lt_div_iff₀ hT, ← hX]
      exact Real.log_lt_log hX0 (not_le.mp hle)
    have hzero : g ((∑ j ∈ S, coordLog B.J j.val) + log (index B.p c) / T B.J) = 0 := by
      rw [log_index_flipSet B S hc]
      exact hg _ hgt
    rw [hzero, mul_zero, mul_zero]

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
