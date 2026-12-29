import HilbertProjectiveInvolutions
import HilbertIntegralUnits

/-! §24. The factorization can be performed inside every integral
projective subgroup. Thus both factors can be chosen simultaneously
in the restricted product, even at residue characteristic two. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Matrix
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem small_square_unit {x : K} (h : ‖x‖ < 1) : ‖x*x+1‖ = 1 := by
  have hs : ‖x*x‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.le).trans_lt h
  refine le_antisymm ((IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le hs.le (norm_one (α:=K)).le)) (le_of_not_gt fun hn => ?_)
  have he := (IsUltrametricDist.norm_add_le_max (x*x+1) (-(x*x))).trans_lt
    (max_lt hn (by rwa [norm_neg]))
  simp at he

theorem integral_reverser (g : (LocalMat K)ˣ) :
    ∃ t ∈ integralPGL K, t*t = 1 ∧ (t*localClass g)*(t*localClass g) = 1 := by
  have build (x y z : K) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1)
      (hd : ‖(reversingMatrix x y z).det‖ = 1)
      (ht : x*(g.val 0 0-g.val 1 1) + y*g.val 1 0 + z*g.val 0 1 = 0) :
      ∃ t ∈ integralPGL K, t*t = 1 ∧ (t*localClass g)*(t*localClass g) = 1 := by
    have hn := norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero)
    refine ⟨_,⟨detUnit ⟨reversingMatrix x y z,hn⟩,⟨?_,hd⟩,rfl⟩,reversing_pair g x y z hn ht⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [detUnit_val,reversingMatrix,hx,hy,hz]
  let d := g.val 0 0 - g.val 1 1
  let c := g.val 1 0
  let b := g.val 0 1
  by_cases he : d = 0
  · exact build 1 0 0 (by simp) (by simp) (by simp) (by simp [reversing_det])
      (by simpa using he)
  have hd := norm_pos_iff.mpr he
  by_cases hc : ‖d‖ ≤ ‖c‖
  · have hp := hd.trans_le hc
    refine build 1 (-d/c) 0 (by simp) ?_ (by simp) (by simp [reversing_det]) ?_
    · rwa [norm_div,norm_neg,div_le_iff₀ hp,one_mul]
    change 1*d + -d/c*c + 0*b = 0
    rw [div_mul_cancel₀ _ (norm_pos_iff.mp hp)]
    ring
  by_cases hb : ‖d‖ ≤ ‖b‖
  · have hp := hd.trans_le hb
    refine build 1 0 (-d/b) (by simp) (by simp) ?_ (by simp [reversing_det]) ?_
    · rwa [norm_div,norm_neg,div_le_iff₀ hp,one_mul]
    change 1*d + 0*c + -d/b*b = 0
    rw [div_mul_cancel₀ _ (norm_pos_iff.mp hp)]
    ring
  have ht : ‖-(c+b)/d‖ < 1 := by
    rw [norm_div,norm_neg,div_lt_iff₀ hd,one_mul]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (lt_of_not_ge hc) (lt_of_not_ge hb))
  refine build (-(c+b)/d) 1 1 ht.le (by simp) (by simp) ?_ ?_
  · rw [reversing_det,norm_neg,one_mul]
    exact small_square_unit ht
  change -(c+b)/d*d + 1*c + 1*b = 0
  rw [div_mul_cancel₀ _ he]
  ring

theorem integral_involutions (g : LocalPGL K) :
    ∃ t ∈ integralPGL K, t*t = 1 ∧ (t*g)*(t*g) = 1 := by
  obtain ⟨m,rfl⟩ := QuotientGroup.mk_surjective g
  exact integral_reverser m

end QuadraticTwists.Hilbert.Hecke
