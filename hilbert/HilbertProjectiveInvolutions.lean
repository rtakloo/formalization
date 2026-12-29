import HilbertLocalLift
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! §24. Factorization modulo scalars in dimension two. The two
factors square to one projectively. This will force triviality of
the modular character without a local unimodularity hypothesis. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Matrix
variable {K : Type} [Field K]
local notation "M" => LocalMat K

theorem traceless_square (g : Mˣ) (h : g.val 0 0 + g.val 1 1 = 0) :
    localClass g * localClass g = 1 := by
  rw [← map_mul,← map_one (localClass (K:=K))]
  symm
  refine (local_class_iff _ _).mpr ⟨Units.mk0 _ (neg_ne_zero.mpr (local_det_ne g)),?_⟩
  have hd : g.val 1 1 = - g.val 0 0 := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,det_fin_two,hd] <;> ring

def reversingMatrix (x y z : K) : M := !![x,y;z,-x]

theorem reversing_det (x y z : K) : (reversingMatrix x y z).det = -(x*x+y*z) := by
  simp [reversingMatrix,det_fin_two]
  ring

theorem reversing_pair (g : Mˣ) (x y z : K)
    (hd : (reversingMatrix x y z).det ≠ 0)
    (ht : x*(g.val 0 0-g.val 1 1) + y*g.val 1 0 + z*g.val 0 1 = 0) :
    let t := localClass (detUnit ⟨reversingMatrix x y z,hd⟩)
    t*t = 1 ∧ (t*localClass g)*(t*localClass g) = 1 := by
  dsimp only
  constructor
  · apply traceless_square
    simp [detUnit_val,reversingMatrix]
  rw [← map_mul]
  apply traceless_square
  simp [detUnit_val,reversingMatrix,Matrix.mul_apply,Fin.sum_univ_two]
  convert ht using 1
  ring

theorem local_involutions (g : LocalPGL K) : ∃ t, t*t = 1 ∧ (t*g)*(t*g) = 1 := by
  obtain ⟨m,rfl⟩ := QuotientGroup.mk_surjective g
  change ∃ t, t*t = 1 ∧ (t*localClass m)*(t*localClass m) = 1
  by_cases hc : m.val 1 0 = 0
  · by_cases hb : m.val 0 1 = 0
    · exact ⟨_,reversing_pair m 0 1 1 (by simp [reversing_det]) (by simp [hb,hc])⟩
    refine ⟨_,reversing_pair m 1 0 ((m.val 1 1 - m.val 0 0)/m.val 0 1)
      (by simp [reversing_det]) ?_⟩
    rw [div_mul_cancel₀ _ hb]
    ring
  refine ⟨_,reversing_pair m 1 ((m.val 1 1 - m.val 0 0)/m.val 1 0) 0
    (by simp [reversing_det]) ?_⟩
  rw [div_mul_cancel₀ _ hc]
  ring

end QuadraticTwists.Hilbert.Hecke
